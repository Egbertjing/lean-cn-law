-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestSpecial
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestCore

/-! 财库〔2018〕2号《政府采购代理机构管理暂行办法》与财库〔2024〕27号附件《政府采购代理机构
监督检查暂行办法》中，已有模块（`Contest/Agency`、`Contest/Inspection`、`Formal/ContestSpecial`）
尚未写进代码的可计算内容。

* 2号文：http://www.ccgp.gov.cn/zcfg/mof/201801/t20180111_9468265.htm （2018-03-01 施行）
* 27号文附件：https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/202412/P020241202534037623819.pdf
  （2025-01-01 施行）

日期一律是 YYYYMMDD 编码的有效公历日期（自然数，按数值比较即按时间先后）；加 10000 即一年后的
对应日。工作日用 `Contest.Calendar`。"及时""必要""合理""妥善""原则上"、事实真伪一律作外部输入。 -/
namespace RuleGauge.Deepen.Inspection

open RuleGauge.Contest
open RuleGauge.Formal.ContestSpecial

/-! ## 2号文第3条：适用事项与章节 -/

/-- 2号文第3条列举的四类事项：名录登记、从业管理、信用评价、监督检查。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive AgencyMatter where
  | registry | practice | credit | supervision
  deriving Repr, DecidableEq

/-- 各条所属事项：第二章第6至10条名录登记，第三章第11至16条从业管理，第四章第17、18条信用评价，
第19至24条监督检查（含第23、24条责任条款）。总则、附则（第1至5条、第25至27条）不属任何一类。 -/
@[legal_model] def ck2MatterOf (article : Nat) : Option AgencyMatter :=
  if 6 ≤ article ∧ article ≤ 10 then some .registry
  else if 11 ≤ article ∧ article ≤ 16 then some .practice
  else if 17 ≤ article ∧ article ≤ 18 then some .credit
  else if 19 ≤ article ∧ article ≤ 24 then some .supervision
  else none

/-- 第3条与第2条合并：对象须是第2条的代理机构，事项须属四类之一。 -/
@[legal_model] def ck2Applies (central intermediary commissioned : Bool) (article : Nat) : Bool :=
  socialAgency central intermediary commissioned && (ck2MatterOf article).isSome

/-- 第6至24条每一条都落在四类事项之一，且只落在一类（函数取值唯一）。 -/
theorem ck2_chapters_cover (n : Nat) (a : 6 ≤ n) (b : n ≤ 24) : (ck2MatterOf n).isSome = true := by
  unfold ck2MatterOf
  by_cases h1 : 6 ≤ n ∧ n ≤ 10
  · simp [h1]
  by_cases h2 : 11 ≤ n ∧ n ≤ 16
  · simp [h1, h2]
  by_cases h3 : 17 ≤ n ∧ n ≤ 18
  · simp [h1, h2, h3]
  have h4 : 19 ≤ n ∧ n ≤ 24 := by omega
  simp [h1, h2, h3, h4]

/-- 反向检验：集中采购机构不论哪一条都不适用；总则附则不是四类事项。 -/
theorem ck2_centre_never_applies (i c : Bool) (n : Nat) : ck2Applies true i c n = false := by
  simp [ck2Applies, socialAgency]

theorem ck2_matter_boundaries :
    ck2MatterOf 5 = none ∧ ck2MatterOf 6 = some .registry ∧ ck2MatterOf 10 = some .registry ∧
    ck2MatterOf 11 = some .practice ∧ ck2MatterOf 16 = some .practice ∧
    ck2MatterOf 17 = some .credit ∧ ck2MatterOf 18 = some .credit ∧
    ck2MatterOf 19 = some .supervision ∧ ck2MatterOf 24 = some .supervision ∧
    ck2MatterOf 25 = none := by decide

/-! ## 2号文第4条与27号文第2、3条的衔接 -/

/-- 2号文第4条：**各级**财政部门对代理机构"从事政府采购代理业务"进行监督管理。没有层级下限，
对象限于政府采购代理业务。 -/
@[legal_model] def ck2MaySupervise (_level : GovLevel) (procurementAgencyBusiness : Bool) : Bool :=
  procurementAgencyBusiness

/-- 27号文的年度检查权限包含在2号文第4条的一般监督权之内。 -/
theorem ck27_annual_within_ck2_supervision (i b : GovLevel) (_h : mayInspectBusiness i b = true) :
    ck2MaySupervise i true = true := rfl

/-- 两文的差别：乡镇财政部门在2号文第4条下可以监督，但不是27号文第2条"县级以上"的年度检查主体。
代理机构的非政府采购业务两文都不管。 -/
theorem ck2_vs_ck27_level_floor (l : GovLevel) :
    ck2MaySupervise .township true = true ∧ mayInspectBusiness .township .township = false ∧
    ck2MaySupervise l false = false := by
  simp [ck2MaySupervise, mayInspectBusiness, countyOrAbove, GovLevel.rank]

/-! ## 2号文第6条：名录由省级建、全国共享 -/

/-- 名录中的一条登记：代理机构与登记所在省（第7条：注册地省级分网）。 -/
@[legal_model] structure RegistryEntry where
  agency : Nat
  province : Nat
  deriving Repr, DecidableEq

/-- 第6条：名录由**省级**财政部门依托中国政府采购网省级分网建立。 -/
@[legal_model] def ck2RegistryBuilder (l : GovLevel) (onProvincialSubnet : Bool) : Bool :=
  decide (l = .provincial) && onProvincialSubnet

/-- 第6条"名录信息全国共享"：全国可见的名录是各省名录之并。 -/
@[legal_model] def ck2NationalRegistry (es : List RegistryEntry) : List Nat :=
  es.map RegistryEntry.agency

/-- 只看采购人所在省名录（违反全国共享）的视图，用作反向检验。 -/
@[legal_model] def ck2LocalView (es : List RegistryEntry) (buyerProvince : Nat) : List Nat :=
  (es.filter (fun e => decide (e.province = buyerProvince))).map RegistryEntry.agency

theorem ck2_registry_builder_iff (l : GovLevel) (s : Bool) :
    ck2RegistryBuilder l s = true ↔ l = .provincial ∧ s = true := by
  simp [ck2RegistryBuilder]

/-- 第6条与第12条衔接：在任何一省登记的代理机构，都在全国名录里，任何省的采购人都可以选
（不受干预时）。 -/
theorem ck2_registered_anywhere_selectable (es : List RegistryEntry) (e : RegistryEntry) (m : e ∈ es) :
    agencyChoiceLawful (ck2NationalRegistry es) e.agency none = true := by
  simp only [agencyChoiceLawful, ck2NationalRegistry, Option.isNone_none, Bool.and_true]
  apply decide_eq_true
  exact List.mem_map.mpr ⟨e, m, rfl⟩

/-- 反向检验：若只认本省名录，外省登记的机构会被错误地判成"名录外"。 -/
theorem ck2_local_view_wrong :
    let es := [RegistryEntry.mk 7 1]
    agencyChoiceLawful (ck2LocalView es 2) 7 none = false ∧
    agencyChoiceLawful (ck2NationalRegistry es) 7 none = true := by decide

/-! ## 2号文第7条第（二）项：法定代表人及每名专职人员的身份证明 -/

/-- 第7条第（二）项：法定代表人和**每一名**专职从业人员都提交了有效身份证明。 -/
@[legal_model] def ck2PersonnelProved (legalRep : Nat) (staff proofs : List Nat) : Bool :=
  (legalRep :: staff).all (fun i => decide (i ∈ proofs))

/-- 用逐人核对的结果替换 `AgencyFile.personnelProof` 后的完整性判断。 -/
@[legal_model] def ck2FileComplete (f : AgencyFile) (legalRep : Nat) (staff proofs : List Nat) : Bool :=
  AgencyFile.complete { f with personnelProof := ck2PersonnelProved legalRep staff proofs }

/-- 反向检验：缺任何一名专职人员的证明，登记材料就不完整。 -/
theorem ck2_missing_staff_proof (f : AgencyFile) (r : Nat) (staff proofs : List Nat) (s : Nat)
    (m : s ∈ staff) (n : s ∉ proofs) : ck2FileComplete f r staff proofs = false := by
  have : ck2PersonnelProved r staff proofs = false := by
    cases h : ck2PersonnelProved r staff proofs
    · rfl
    · simp [ck2PersonnelProved, List.all_eq_true] at h
      exact absurd (h.2 s m) n
  simp [ck2FileComplete, AgencyFile.complete, this]

theorem ck2_missing_legal_rep_proof (f : AgencyFile) (r : Nat) (staff proofs : List Nat)
    (n : r ∉ proofs) : ck2FileComplete f r staff proofs = false := by
  simp [ck2FileComplete, AgencyFile.complete, ck2PersonnelProved, n]

/-- 逐人证明齐全时，与原有勾选式 `AgencyFile.complete` 一致。 -/
theorem ck2_file_matches (f : AgencyFile) (r : Nat) (staff proofs : List Nat)
    (h : ck2PersonnelProved r staff proofs = true) :
    ck2FileComplete f r staff proofs = AgencyFile.complete { f with personnelProof := true } := by
  simp [ck2FileComplete, h]

/-! ## 2号文第8条：开通操作权限 -/

/-- 第8条列举的操作权限："信息发布、专家抽取等"（"等"表明不穷尽，这里只列原文点名的两项）。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive AgencyPermission where
  | publishNotices | drawExperts
  deriving Repr, DecidableEq

/-- 第8条：登记信息完整清晰的才开通权限；不完整的告知完善，不开通。 -/
@[legal_model] def ck2Permissions : Registration → List AgencyPermission
  | .grantAccess => [.publishNotices, .drawExperts]
  | _ => []

/-- 抽取专家的权限以注册地登记、材料完整、清晰为前提。 -/
theorem ck2_expert_draw_needs_registration (f : AgencyFile) (c : Bool) :
    AgencyPermission.drawExperts ∈ ck2Permissions (registerAgency f c) ↔
      f.filingProvince = f.registrationProvince ∧ f.complete = true ∧ c = true := by
  rw [← registration_gate]
  cases registerAgency f c <;> simp [ck2Permissions]

/-- 反向检验：材料不完整时没有任何权限。 -/
theorem ck2_incomplete_no_permission (f : AgencyFile) (c : Bool) (p : f.filingProvince = f.registrationProvince)
    (h : f.complete = false) : ck2Permissions (registerAgency f c) = [] := by
  simp [registerAgency, p, h, ck2Permissions]

/-! ## 2号文第9条：跨省从业的责任归属 -/

/-- 第9条拆成两方义务：代理机构须向从业地申请开通；从业地财政部门不得要求重复提交、不得强制设分支。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive AwayAccess where
  | homeProvince | deptBreach | agencyMustApply | granted
  deriving Repr, DecidableEq

@[legal_model] def ck2AwayAccess (home away : Nat) (applied resubmitRequired branchRequired : Bool) : AwayAccess :=
  if home = away then .homeProvince
  else if resubmitRequired || branchRequired then .deptBreach
  else if !applied then .agencyMustApply else .granted

/-- 从业地要求重复提交或设分支时，违规的是从业地财政部门，不论代理机构是否已申请。 -/
theorem ck2_breach_is_department (h a : Nat) (ne : h ≠ a) (ap r b : Bool) (rb : (r || b) = true) :
    ck2AwayAccess h a ap r b = .deptBreach := by
  simp [ck2AwayAccess, ne, rb]

/-- 与原有 `localAccess` 的关系：原函数的 `some false` 把"代理机构未申请"和"财政部门违规"合在一起，
这里分开；两者在"合规"上一致。 -/
theorem ck2_away_matches_localAccess (h a : Nat) (ap r b : Bool) :
    (localAccess h a ap r b = some true ↔ ck2AwayAccess h a ap r b = .granted) ∧
    (localAccess h a ap r b = none ↔ ck2AwayAccess h a ap r b = .homeProvince) := by
  unfold localAccess ck2AwayAccess
  by_cases e : h = a <;> cases ap <;> cases r <;> cases b <;> simp [e]

/-! ## 2号文第15条：代理费的支付人 -/

/-- 第15条第一款只允许两种支付人：中标成交供应商或采购人。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive FeePayer where
  | winner | buyer | losingSupplier | other
  deriving Repr, DecidableEq

@[legal_model] def ck2FeePayerAllowed : FeePayer → Bool
  | .winner | .buyer => true
  | _ => false

@[legal_model] structure Ck2Fee where
  payer : FeePayer
  fee : Nat
  /-- 分散采购限额标准（地方规定，外部输入）。 -/
  threshold : Nat
  includedInOffer : Bool
  methodInDocuments : Bool
  rateInDocuments : Bool
  /-- 随中标、成交结果一并公开了具体收费标准、收费金额。 -/
  rateWithResult : Bool
  amountWithResult : Bool
  deriving Repr

/-- 第15条的硬性部分：支付人在两者之内；供应商支付时报价含代理费；采购文件明示方式和标准；
随结果公开标准和金额。 -/
@[legal_model] def ck2FeeLawful (f : Ck2Fee) : Bool :=
  ck2FeePayerAllowed f.payer && (f.payer != .winner || f.includedInOffer) &&
  f.methodInDocuments && f.rateInDocuments && f.rateWithResult && f.amountWithResult

/-- 第15条第一款末句"原则上由中标、成交供应商支付"：超过限额（不含本数）仍由采购人支付，
是偏离原则、需要说明，不是违法。 -/
@[legal_model] def ck2FeePresumptionDeparture (f : Ck2Fee) : Bool :=
  decide (f.threshold < f.fee) && decide (f.payer = .buyer)

/-- 反向检验：向未中标供应商或其他人收代理费，其他条件再齐全也不合规。 -/
theorem ck2_losing_bidders_cannot_pay (f : Ck2Fee) (h : f.payer = .losingSupplier ∨ f.payer = .other) :
    ck2FeeLawful f = false := by
  rcases h with h | h <;> simp [ck2FeeLawful, ck2FeePayerAllowed, h]

/-- 偏离"原则上"与合法性无关：合法性不看限额，偏离只在采购人支付且超过限额时出现。 -/
theorem ck2_fee_lawful_ignores_threshold (f : Ck2Fee) (t : Nat) :
    ck2FeeLawful { f with threshold := t } = ck2FeeLawful f := rfl

theorem ck2_departure_iff (f : Ck2Fee) :
    ck2FeePresumptionDeparture f = true ↔ f.threshold < f.fee ∧ f.payer = .buyer := by
  simp [ck2FeePresumptionDeparture]

/-- 两种合法支付人下，与原有 `feeChecks` 的第一项一致。 -/
theorem ck2_fee_matches_feeChecks (f : Ck2Fee) (h : f.payer = .winner ∨ f.payer = .buyer) :
    ck2FeeLawful f = (feeChecks ⟨f.fee, f.threshold, decide (f.payer = .winner), f.includedInOffer,
      f.methodInDocuments, f.rateInDocuments, f.rateWithResult, f.amountWithResult⟩).1 := by
  rcases h with h | h <;> simp [ck2FeeLawful, ck2FeePayerAllowed, feeChecks, h, Bool.and_assoc]

/-! ## 2号文第16条：十五年的日期算术 -/

/-- 第16条"从采购结束之日起至少十五年"（与政府采购法第42条同）。按民法典第201、202条，开始当日
不计入，到期年的对应日为最后一日（无对应日取月末日，YYYYMMDD 数值比较下结果相同），故最早
可以处置的日期是对应日之后。 -/
@[legal_model] def ck2MayDispose (endYmd disposeYmd : Nat) : Bool := decide (endYmd + 150000 < disposeYmd)

/-- 反向检验：十五周年当日处置仍在保存期内。 -/
theorem ck2_dispose_on_anniversary_too_early (e : Nat) : ck2MayDispose e (e + 150000) = false := by
  simp [ck2MayDispose]

theorem ck2_dispose_after_anniversary (e : Nat) : ck2MayDispose e (e + 150001) = true := by
  simp [ck2MayDispose]

theorem ck2_dispose_monotone (e d d' : Nat) (le : d ≤ d') (h : ck2MayDispose e d = true) :
    ck2MayDispose e d' = true := by
  simp [ck2MayDispose] at *; omega

/-- 2020-02-29 结束的采购：2035 年无 2 月 29 日，最后一日是 2035-02-28，最早处置日 2035-03-01。 -/
theorem ck2_leap_day_end :
    ck2MayDispose 20200229 20350228 = false ∧ ck2MayDispose 20200229 20350301 = true := by decide

/-! ## 2号文第17、18条：信用评价中各方的角色 -/

/-- 第17、18条：采购人、评审专家应当记录；供应商可以记录；代理机构只能查询并作说明。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive CreditRole where
  | mustRecord | mayRecord | queryAndExplain | noRole
  deriving Repr, DecidableEq

@[legal_model] def ck2CreditRole : InspectedParty → CreditRole
  | .buyer | .expert => .mustRecord
  | .supplier => .mayRecord
  | .agency => .queryAndExplain
  | .other => .noRole

@[legal_model] def raterParty : Rater → InspectedParty
  | .buyer => .buyer
  | .expert => .expert
  | .supplier => .supplier

/-- 与原有 `agencyRating` 的"是否必须记录"一致。 -/
theorem ck2_role_matches_rating (cal : Calendar) (r : Rater) (a b d : Nat) :
    (agencyRating cal r a b d).1 = decide (ck2CreditRole (raterParty r) = .mustRecord) := by
  cases r <;> simp [agencyRating, ck2CreditRole, raterParty]

/-- 反向检验：代理机构不是评价主体，不能给自己评价。 -/
theorem ck2_agency_cannot_rate_itself (p : InspectedParty) (h : ck2CreditRole p = .mustRecord ∨
    ck2CreditRole p = .mayRecord) : p ≠ .agency := by
  intro e; subst e; simp [ck2CreditRole] at h

/-- 第18条"5个工作日内"：第5个工作日记录按时，第6个逾期（逐日都是工作日的日历上）。 -/
theorem ck2_rating_fifth_workday :
    (agencyRating (List.replicate 20 true) .buyer 0 0 5).2 = some true ∧
    (agencyRating (List.replicate 20 true) .buyer 0 0 6).2 = some false ∧
    (agencyRating (List.replicate 20 true) .expert 9 0 5).2 = some true := by decide

/-! ## 2号文第22条：禁业处罚后的逐项目处置与禁业期 -/

@[legal_model] structure BarredProject where
  ident : Nat
  signed : Bool
  started : Bool
  objectivelyImpossible : Bool
  deriving Repr

/-- 第22条：受禁止代理处罚的，对每一个已签协议的项目分别处置。 -/
@[legal_model] def ck2BarPlan (barred : Bool) (ps : List BarredProject) : List (Nat × AgencyWork) :=
  ps.map fun p => (p.ident, onAgencyBar barred p.signed p.started p.objectivelyImpossible)

/-- 第22条第（一）项：尚未开始执行的项目一律终止，"客观原因无法终止"只在第（二）项起作用。 -/
theorem ck2_unstarted_always_terminated (i : Bool) :
    onAgencyBar true true false i = .terminate := by cases i <;> rfl

/-- 每个项目都有处置结论，受处罚时没有一个是"未受禁止"。 -/
theorem ck2_bar_plan_total (ps : List BarredProject) :
    (ck2BarPlan true ps).length = ps.length ∧ ∀ x ∈ ck2BarPlan true ps, x.2 ≠ .noBar := by
  refine ⟨by simp [ck2BarPlan], ?_⟩
  intro x m
  simp only [ck2BarPlan, List.mem_map] at m
  obtain ⟨p, _, rfl⟩ := m
  cases p.signed <;> cases p.started <;> cases p.objectivelyImpossible <;> simp [onAgencyBar]

/-- 法第78条：禁止期一至三年。 -/
@[legal_model] def ck2BarYearsValid (years : Nat) : Bool :=
  decide (exclusionYears.lower ≤ years ∧ years ≤ exclusionYears.upper)

/-- 第22条"及时停止代理业务"：禁业期内新签委托代理协议即违反。期间自处罚生效日起，按民法典
第201、202条到期年对应日为最后一日。 -/
@[legal_model] def ck2NewMandateDuringBar (barStart years signYmd : Nat) : Bool :=
  decide (barStart ≤ signYmd ∧ signYmd ≤ barStart + years * 10000)

theorem ck2_bar_years_band : ck2BarYearsValid 0 = false ∧ ck2BarYearsValid 1 = true ∧
    ck2BarYearsValid 3 = true ∧ ck2BarYearsValid 4 = false := by decide

/-- 反向检验：禁业最后一日签约仍在期内；次日起不再受限。 -/
theorem ck2_bar_last_day (s y : Nat) :
    ck2NewMandateDuringBar s y (s + y * 10000) = true ∧
    ck2NewMandateDuringBar s y (s + y * 10000 + 1) = false := by
  simp [ck2NewMandateDuringBar]

/-! ## 2号文第23、24条：去向并存 -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive AgencyRoute where
  | adminPenalty | judicial | civilLiability | discipline
  deriving Repr, DecidableEq

/-- 第23条：违法行为按政府采购法律法规处理；涉嫌犯罪的同时移送司法；造成损失的另承担民事责任。
三个去向可以并存。 -/
@[legal_model] def ck2Art23Routes (violation crimeSuspected damage cause : Bool) : List AgencyRoute :=
  (if violation then [.adminPenalty] else []) ++
  (if violation && crimeSuspected then [.judicial] else []) ++
  (if civil violation damage cause then [.civilLiability] else [])

/-- 第24条：财政部门工作人员滥用职权等追究责任；涉嫌犯罪的移送司法。 -/
@[legal_model] def ck2Art24Routes (misconduct crimeSuspected : Bool) : List AgencyRoute :=
  (if misconduct then [.discipline] else []) ++
  (if oversightReferral misconduct crimeSuspected then [.judicial] else [])

theorem ck2_art23_coexist :
    ck2Art23Routes true true true true = [.adminPenalty, .judicial, .civilLiability] := by decide

theorem ck2_art23_civil_iff (v c d k : Bool) :
    AgencyRoute.civilLiability ∈ ck2Art23Routes v c d k ↔ civil v d k = true := by
  cases v <;> cases c <;> cases d <;> cases k <;> decide

/-- 反向检验：没有违法行为，就没有任何去向（嫌疑或损失单独不够）。 -/
theorem ck2_art23_needs_violation (c d k : Bool) : ck2Art23Routes false c d k = [] := by
  cases c <;> cases d <;> cases k <;> decide

theorem ck2_art24_judicial_iff (m s : Bool) :
    AgencyRoute.judicial ∈ ck2Art24Routes m s ↔ oversightReferral m s = true := by
  cases m <;> cases s <;> decide

/-! ## 27号文第3、7、8条：谁来统筹，财政部检查后谁不再查 -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Ck27Tier where
  | annual | triennial | other
  deriving Repr, DecidableEq

/-- 第7、8条的分档（同时符合两档时按第7条：每年一次的检查也满足三年一次）。 -/
@[legal_model] def ck27Tier (p : Portfolio) : Ck27Tier :=
  if annualTest p then .annual else if triennialTest p then .triennial else .other

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Coordinator where
  | ministry | homeProvince
  deriving Repr, DecidableEq

/-- 第7条：财政部或注册地省级财政部门统筹实施；第8条：只由注册地省级财政部门统筹实施。 -/
@[legal_model] def ck27Coordinators : Ck27Tier → List Coordinator
  | .annual => [.ministry, .homeProvince]
  | .triennial => [.homeProvince]
  | .other => []

theorem ck27_triennial_not_ministry : Coordinator.ministry ∉ ck27Coordinators .triennial := by decide

/-- 第7条第二句：财政部当年检查过的第7条机构，注册地**省级**财政部门当年不再检查。 -/
@[legal_model] def ck27HomeProvinceSkips (t : Ck27Tier) (ministryCheckedThisYear : Bool) : Bool :=
  decide (t = .annual) && ministryCheckedThisYear

/-- 业务所在层级和行政区（区号由调用方统一，省、市、县各有编号）。 -/
@[legal_model] structure BusinessSite where
  level : GovLevel
  region : Nat
  deriving Repr, DecidableEq

/-- 第3条第二款各级各查本级业务，叠加第7条第二句的"注册地省级当年不再检查"。 -/
@[legal_model] def ck27Inspectors (homeProvince : Nat) (t : Ck27Tier) (ministryChecked : Bool)
    (sites : List BusinessSite) : List BusinessSite :=
  sites.filter fun s => countyOrAbove s.level &&
    !(ck27HomeProvinceSkips t ministryChecked && decide (s.level = .provincial) &&
      decide (s.region = homeProvince))

/-- 财政部检查后，注册地省级业务当年不再查。 -/
theorem ck27_ministry_check_skips_home (h : Nat) (sites : List BusinessSite) :
    BusinessSite.mk .provincial h ∉ ck27Inspectors h .annual true sites := by
  simp [ck27Inspectors, ck27HomeProvinceSkips]

/-- 第7条第二句"财政部检查的代理机构，其工商登记注册所在地的省级财政部门当年不再检查"免的是注册地
省级财政部门对**该机构**的当年检查，不是某个省份免检。**这只是本项目 `ck27Inspectors` 过滤条件的
计算结果**：外省省级、注册地省内市县的本级业务按第3条第二款照常由各该财政部门检查（不把免检扩张到
原文没写的主体）；不证明原文有冲突或空档。 -/
theorem ck27_ministry_check_leaves_others (h other city : Nat) (ne : other ≠ h) :
    let sites := [BusinessSite.mk .provincial h, ⟨.provincial, other⟩, ⟨.city, city⟩]
    ck27Inspectors h .annual true sites = [⟨.provincial, other⟩, ⟨.city, city⟩] := by
  simp [ck27Inspectors, ck27HomeProvinceSkips, countyOrAbove, GovLevel.rank, ne]

/-- 反向检验：第8条（三年档）机构不因财政部检查而免查。 -/
theorem ck27_triennial_no_skip (h : Nat) (m : Bool) (sites : List BusinessSite) :
    ck27Inspectors h .triennial m sites = sites.filter fun s => countyOrAbove s.level := by
  simp [ck27Inspectors, ck27HomeProvinceSkips]

/-! ## 27号文第6条：全国执业数据归口注册地省 -/

@[legal_model] structure PracticeRecord where
  province : Nat
  projects : Nat
  deriving Repr

/-- 第6条：注册地省级财政部门统计该独立法人在**全国范围内**的执业数据（各省记录之和）。 -/
@[legal_model] def ck27HomeStats (home : Nat) (independent : Bool) (rs : List PracticeRecord) : Option Nat :=
  (statsProvince home independent).map fun _ => (rs.map PracticeRecord.projects).sum

/-- 只统计注册地本省的口径，用作反向检验。 -/
@[legal_model] def ck27LocalOnly (home : Nat) (rs : List PracticeRecord) : Nat :=
  ((rs.filter fun r => decide (r.province = home)).map PracticeRecord.projects).sum

theorem ck27_stats_nationwide (h : Nat) (rs : List PracticeRecord) (r : PracticeRecord) :
    ck27HomeStats h true (r :: rs) = (ck27HomeStats h true rs).map (r.projects + ·) := by
  simp [ck27HomeStats, statsProvince]

/-- 反向检验：本省 100 个、外省 60 个中央及省级项目。全国口径 160 个达到第7条（二）150 个，
只算本省会漏判为非年度档。 -/
theorem ck27_local_only_undercounts :
    let rs := [PracticeRecord.mk 1 100, ⟨2, 60⟩]
    ck27HomeStats 1 true rs = some 160 ∧ ck27LocalOnly 1 rs = 100 ∧
    annualTest ⟨true, 0, 160, 0, 0⟩ = true ∧ annualTest ⟨true, 0, 100, 0, 0⟩ = false := by decide

/-! ## 27号文第7、8、35条：从带日期的记录算出分档指标 -/

/-- 一条中标成交结果。`client`：采购人；`centralOrProvincial`：该采购人是否中央或省级预算单位。 -/
@[legal_model] structure Ck27Award where
  project : Nat
  lot : Nat
  client : Nat
  centralOrProvincial : Bool
  resultYmd : Option Nat
  amountYuan : Nat
  deriving Repr

/-- 一项业务往来（不论是否已出结果）：第7条（一）、第8条（一）数的是"开展政府采购业务"的
预算单位家数，不是第35条的"项目"。 -/
@[legal_model] structure Ck27Engagement where
  client : Nat
  centralOrProvincial : Bool
  ymd : Nat
  deriving Repr

/-- 登记备案的专职人员任职区间：`untilYmd` 为注销备案日（当日起不再计入）。 -/
@[legal_model] structure StaffSpell where
  ident : Nat
  fromYmd : Nat
  untilYmd : Option Nat
  deriving Repr

@[legal_model] def ck27InYear (y ymd : Nat) : Bool := decide (ymd / 10000 = y)

/-- 第7条（二）、第8条（二）：上年度已产生结果的中央及省级项目，分包、多次采购按一个项目（第35条）。 -/
@[legal_model] def ck27Projects (y : Nat) (xs : List Ck27Award) : Nat :=
  ((xs.filter fun x => x.resultYmd.any (ck27InYear y) && x.centralOrProvincial).map
    Ck27Award.project).eraseDups.length

/-- 每个（项目, 包）只计一次金额（同一包的重复公告不重复累加）；不同包的金额相加。 -/
@[legal_model] def ck27LotAmounts : List Ck27Award → List ((Nat × Nat) × Nat)
  | [] => []
  | x :: xs =>
    let rest := ck27LotAmounts xs
    if rest.any (fun r => decide (r.1 = (x.project, x.lot))) then rest
    else ((x.project, x.lot), x.amountYuan) :: rest

/-- 第7条（三）、第8条（三）：上年度中标成交金额累计（不限中央及省级）。 -/
@[legal_model] def ck27Amount (y : Nat) (xs : List Ck27Award) : Nat :=
  ((ck27LotAmounts (xs.filter fun x => x.resultYmd.any (ck27InYear y))).map Prod.snd).sum

/-- 第7条（一）、第8条（一）：上年度服务的中央及省级预算单位家数。 -/
@[legal_model] def ck27Clients (y : Nat) (es : List Ck27Engagement) : Nat :=
  ((es.filter fun e => ck27InYear y e.ymd && e.centralOrProvincial).map Ck27Engagement.client).eraseDups.length

/-- 第7条（四）、第8条（四）：上年末（12月31日）登记备案的专职人员数。 -/
@[legal_model] def ck27StaffAt (d : Nat) (ss : List StaffSpell) : Nat :=
  ((ss.filter fun s => decide (s.fromYmd ≤ d) && s.untilYmd.all (d < ·)).map StaffSpell.ident).eraseDups.length

/-- 检查年度 `year` 的分档数据，全部取上一年度（上年末）。 -/
@[legal_model] def ck27Portfolio (independent : Bool) (year : Nat) (es : List Ck27Engagement) (xs : List Ck27Award)
    (ss : List StaffSpell) : Portfolio :=
  ⟨independent, ck27Clients (year - 1) es, ck27Projects (year - 1) xs, ck27Amount (year - 1) xs,
    ck27StaffAt ((year - 1) * 10000 + 1231) ss⟩

@[legal_model] def ck27ToAwardRecord (y : Nat) (x : Ck27Award) : AwardRecord :=
  ⟨x.project, x.client, x.centralOrProvincial, x.resultYmd.any (ck27InYear y)⟩

/-- 项目数与原有 `projectIds`（第35条去重）一致。 -/
theorem ck27_projects_match (y : Nat) (xs : List Ck27Award) :
    ck27Projects y xs = (projectIds (xs.map (ck27ToAwardRecord y)) true).length := by
  simp [ck27Projects, projectIds, ck27ToAwardRecord, List.filter_map, Function.comp_def, Bool.and_comm]

/-- 同一包的重复记录不增加金额。 -/
theorem ck27_amount_dup_lot (x : Ck27Award) (xs : List Ck27Award)
    (h : (ck27LotAmounts xs).any (fun r => decide (r.1 = (x.project, x.lot))) = true) :
    ck27LotAmounts (x :: xs) = ck27LotAmounts xs := by
  simp only [ck27LotAmounts]; simp [h]

/-- 反向检验：同一项目两次采购（一次废标、一次出结果）算一个项目；未出结果的不计；
上一年度之前的结果不计。 -/
theorem ck27_projects_examples :
    let a : Ck27Award := ⟨1, 0, 9, true, none, 0⟩
    let b : Ck27Award := ⟨1, 0, 9, true, some 20250610, 500⟩
    let c : Ck27Award := ⟨2, 0, 9, true, some 20240610, 700⟩
    ck27Projects 2025 [a, b, c] = 1 ∧ ck27Amount 2025 [a, b, b, c] = 500 := by decide

/-- 开展业务但尚无结果的预算单位照样计入家数，而这类项目不计入项目数（第35条只管"项目"）。 -/
theorem ck27_clients_not_results :
    ck27Clients 2025 [⟨9, true, 20250301⟩] = 1 ∧
    ck27Projects 2025 [⟨1, 0, 9, true, none, 0⟩] = 0 := by decide

/-- 年末当日注销备案的人员不计入；当日新备案的计入。 -/
theorem ck27_staff_year_end :
    ck27StaffAt 20251231 [⟨1, 20250101, some 20251231⟩, ⟨2, 20251231, none⟩] = 1 := by decide

/-- 第36条"以上"含本数：15 亿元整进入年度档，差一元且不低于 6 亿元进入三年档。 -/
theorem ck27_amount_boundary :
    annualTest ⟨true, 0, 0, 1500000000, 0⟩ = true ∧
    annualTest ⟨true, 0, 0, 1499999999, 0⟩ = false ∧
    triennialTest ⟨true, 0, 0, 1499999999, 0⟩ = true ∧
    triennialTest ⟨true, 0, 0, 599999999, 0⟩ = false := by decide

/-! ## 27号文第9条：按日期算的重点检查对象 -/

@[legal_model] structure Ck27PriorityFacts where
  firstBusiness : Option Nat
  registered : Option Nat
  /-- （案件号, 被投诉举报业务的日期, 是否查证属实） -/
  complaints : List (Nat × Nat × Bool)
  /-- （处罚决定号, 处罚日期, 是否因政府采购执业行为） -/
  penalties : List (Nat × Nat × Bool)
  seriousLead : Bool
  deriving Repr

/-- 第9条（一）：截至检查日已开展业务、但尚未进入名录。 -/
@[legal_model] def ck27Unregistered (firstBusiness registered : Option Nat) (inspectionYmd : Nat) : Bool :=
  firstBusiness.any (· < inspectionYmd) && registered.all (inspectionYmd ≤ ·)

/-- 第9条（二）的窗口：检查年度前一年开展的业务；（三）的窗口：检查年度前三个年度。 -/
@[legal_model] def ck27Evidence (year inspectionYmd : Nat) (f : Ck27PriorityFacts) : PriorityEvidence :=
  ⟨ck27Unregistered f.firstBusiness f.registered inspectionYmd,
   (f.complaints.filter fun c => c.2.2 && ck27InYear (year - 1) c.2.1).map Prod.fst,
   (f.penalties.filter fun p => p.2.2 && decide (year - 3 ≤ p.2.1 / 10000 ∧ p.2.1 / 10000 < year)).map Prod.fst,
   f.seriousLead⟩

@[legal_model] def ck27PriorityAt (year inspectionYmd : Nat) (f : Ck27PriorityFacts) : Bool :=
  priorityTest (ck27Evidence year inspectionYmd f)

/-- 第9条（二）"三次以上"、（三）"两次以上"含本数；查证不属实的、窗口外的、非执业行为的处罚不计。 -/
theorem ck27_priority_examples :
    ck27PriorityAt 2026 20260301 ⟨some 20200101, some 20200101,
      [(1, 20250105, true), (2, 20250405, true), (3, 20250905, true)], [], false⟩ = true ∧
    ck27PriorityAt 2026 20260301 ⟨some 20200101, some 20200101,
      [(1, 20250105, true), (2, 20250405, true), (3, 20250905, false)], [], false⟩ = false ∧
    ck27PriorityAt 2026 20260301 ⟨some 20200101, some 20200101,
      [(1, 20240105, true), (2, 20250405, true), (3, 20250905, true)], [], false⟩ = false ∧
    ck27PriorityAt 2026 20260301 ⟨some 20200101, some 20200101, [],
      [(1, 20230105, true), (2, 20251205, true)], false⟩ = true ∧
    ck27PriorityAt 2026 20260301 ⟨some 20200101, some 20200101, [],
      [(1, 20220105, true), (2, 20251205, true)], false⟩ = false ∧
    ck27PriorityAt 2026 20260301 ⟨some 20200101, some 20200101, [],
      [(1, 20230105, false), (2, 20251205, true)], false⟩ = false := by decide

/-- 反向检验：已开展业务而检查日仍未登记的，即使其他三项都不成立，也是重点对象。 -/
theorem ck27_unregistered_priority (b t y : Nat) (lt : b < t) (f : Ck27PriorityFacts)
    (h1 : f.firstBusiness = some b) (h2 : f.registered = none) : ck27PriorityAt y t f = true := by
  simp [ck27PriorityAt, ck27Evidence, priorityTest, ck27Unregistered, h1, h2, lt]

theorem ck27_no_business_not_unregistered (r : Option Nat) (t : Nat) :
    ck27Unregistered none r t = false := by simp [ck27Unregistered]

/-! ## 27号文第10、11条：新登记机构的两年窗口和此后的周期 -/

/-- 第10条的阶段：自首次代理业务起两年内（第36条"内"含本数，第二个周年日当日仍在内）。
`isNew = false` 为第10条以外的机构。 -/
@[legal_model] def ck27Phase (isNew : Bool) (firstBusiness : Option Nat) (today : Nat) : FirstBusiness :=
  if !isNew then .established else
  match firstBusiness with
  | none => .registeredOnly
  | some b => if today ≤ b + 20000 then .firstTwoYears else .later

/-- 第10条"前两年内至少检查一次"：有一次检查落在首次业务之日至第二个周年日之间。 -/
@[legal_model] def ck27FirstWindowMet (firstBusiness : Nat) (inspections : List Nat) : Bool :=
  inspections.any fun i => decide (firstBusiness ≤ i ∧ i ≤ firstBusiness + 20000)

theorem ck27_phase_boundary (b : Nat) :
    ck27Phase true (some b) (b + 20000) = .firstTwoYears ∧
    ck27Phase true (some b) (b + 20001) = .later ∧ ck27Phase true none b = .registeredOnly := by
  simp [ck27Phase]

theorem ck27_first_window_edge (b : Nat) :
    ck27FirstWindowMet b [b + 20000] = true ∧ ck27FirstWindowMet b [b + 20001] = false := by
  simp [ck27FirstWindowMet]

/-- 第7、8、10、11条的"原则上"周期：距上次检查的年数（重点对象、已登记未开始业务的不按周期算，
后者见 `ck27DueByR`）。 -/
@[legal_model] def ck27CycleYears : Frequency → Option Nat
  | .oneYear | .concurrent => some 1
  | .threeYears => some 3
  | .fiveYears => some 5
  | .atLeastOnceInTwo => some 2
  | .priorityOnly | .checkStart => none

/-- 按原则周期，上次检查 `last` 后最晚应在此日前再查（"原则上"：超出只是偏离原则，交人工）。 -/
@[legal_model] def ck27DueBy (f : Frequency) (last : Nat) : Option Nat :=
  (ck27CycleYears f).map fun y => last + y * 10000

/-- 已登记、尚未首次代理业务的新机构（`.checkStart`）适用哪个周期，原文未明：第10条的两年窗口
"自首次代理政府采购业务起"算，尚未起算；第11条对"第七条、第八条、第九条、第十条规定情形之外"的
机构每五年一次。`awaitFirstBusiness` = 本项目原读法：新登记机构属第10条情形、不落入第11条，
没有业务前不排周期（返回 `none`，交人工）；`art11Fallback` = 按第11条兜底每五年一次。
本项目暂不替律师选，默认 `awaitFirstBusiness` 只是返回待人工。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive RegisteredOnlyReading where
  | awaitFirstBusiness | art11Fallback
  deriving Repr, DecidableEq

@[legal_model] def ck27DueByR (f : Frequency) (last : Nat)
    (reading : RegisteredOnlyReading := .awaitFirstBusiness) : Option Nat :=
  match f, reading with
  | .checkStart, .art11Fallback => some (last + 50000)
  | _, _ => ck27DueBy f last

/-- review3 r6 第10条的例子：已登记无业务的机构，原读法算不出周期（待人工），第11条兜底读法为五年；
其他档位两种读法结论相同。 -/
theorem ck27_registered_only_readings (l : Nat) (f : Frequency) (h : f ≠ .checkStart) :
    ck27DueByR .checkStart l = none ∧ ck27DueByR .checkStart l .art11Fallback = some (l + 50000) ∧
    ck27DueByR f l .art11Fallback = ck27DueBy f l := by
  refine ⟨by simp [ck27DueByR, ck27DueBy, ck27CycleYears], by simp [ck27DueByR], ?_⟩
  cases f <;> simp_all [ck27DueByR]

/-- 同时符合第7、8条的，按每年一次的周期检查也满足三年一次，两条不冲突。 -/
theorem ck27_concurrent_satisfies_both (last next : Nat)
    (h : (ck27DueBy .concurrent last).all (next ≤ ·) = true) :
    (ck27DueBy .threeYears last).all (next ≤ ·) = true := by
  simp [ck27DueBy, ck27CycleYears] at *; omega

/-- 周期越长到期越晚：年度 ≤ 三年 ≤ 五年。 -/
theorem ck27_cycle_order (l : Nat) :
    ck27DueBy .oneYear l = some (l + 10000) ∧ ck27DueBy .threeYears l = some (l + 30000) ∧
    ck27DueBy .fiveYears l = some (l + 50000) ∧ ck27DueBy .priorityOnly l = none := by
  simp [ck27DueBy, ck27CycleYears]

/-- 第10条与第7至9条衔接：新登记机构符合第7条的，按年度检查，不按两年窗口。 -/
theorem ck27_new_agency_defers_to_art7 (p : Portfolio) (f : PriorityEvidence) (b t : Nat)
    (a : annualTest p = true) (n : triennialTest p = false) :
    frequency p f (ck27Phase true (some b) t) = .oneYear := by
  simp [frequency, a, n]

/-! ## 27号文第12条：本省家数由各机构分档汇总 -/

/-- 第12条：本省（注册地）符合第7条、第8条的机构家数。同时符合两条的在两边都计入。 -/
@[legal_model] def ck27ProvinceCounts (ps : List Portfolio) : Nat × Nat :=
  ((ps.filter annualTest).length, (ps.filter triennialTest).length)

@[legal_model] def ck27ProvinceDiscretion (ps : List Portfolio) : Bool :=
  regionalDiscretion (ck27ProvinceCounts ps).1 (ck27ProvinceCounts ps).2

/-- 增加一家机构不会使已有的统筹空间消失。 -/
theorem ck27_discretion_monotone (ps : List Portfolio) (p : Portfolio)
    (h : ck27ProvinceDiscretion ps = true) : ck27ProvinceDiscretion (p :: ps) = true := by
  unfold ck27ProvinceDiscretion regionalDiscretion ck27ProvinceCounts at *
  apply decide_eq_true
  rcases of_decide_eq_true h with h | h
  · left
    by_cases a : annualTest p = true <;> simp [a] <;> omega
  · right
    by_cases a : triennialTest p = true <;> simp [a] <;> omega

/-- 反向检验：恰好 10 家年度档、30 家三年档时没有统筹空间（"超过"不含本数）。 -/
theorem ck27_counts_edge :
    let a : Portfolio := ⟨true, 50, 0, 0, 0⟩
    let t : Portfolio := ⟨true, 20, 0, 0, 0⟩
    ck27ProvinceDiscretion (List.replicate 10 a ++ List.replicate 30 t) = false ∧
    ck27ProvinceDiscretion (List.replicate 11 a ++ List.replicate 30 t) = true := by decide

/-! ## 27号文第17条第（五）项与2号文第14条 -/

/-- 27号文第17条（五）"未按规定对评审活动进行录音录像"：由2号文第14条的全程覆盖算出是否列为问题。 -/
@[legal_model] def ck27RecordingFinding (sessions recs : List Span) : List CheckPoint :=
  if sessions.all (fullyRecorded recs) then [] else [.recording]

theorem ck27_recording_finding_iff (sessions recs : List Span) :
    CheckPoint.recording ∈ ck27RecordingFinding sessions recs ↔
      sessions.all (fullyRecorded recs) = false := by
  unfold ck27RecordingFinding; split <;> simp_all

/-- 反向检验：评审时段中间断了一分钟，就列为第17条（五）的问题。 -/
theorem ck27_recording_gap_flagged :
    ck27RecordingFinding [⟨0, 10⟩] [⟨0, 5⟩, ⟨6, 10⟩] = [.recording] ∧
    ck27RecordingFinding [⟨0, 10⟩] [⟨0, 10⟩] = [] := by decide

/-! ## 27号文第22条：项目清单完整与"5个工作日内" -/

/-- 第22条：报送检查当期内代理的**所有**项目，不限已出结果的。 -/
@[legal_model] def ck27ListComplete (handled submitted : List Nat) : Bool :=
  handled.all fun p => decide (p ∈ submitted)

/-- 反向检验：漏报一个尚无结果的项目，清单就不完整（第35条只限定第7、8条的计数，不限清单）。 -/
theorem ck27_list_missing (hs ss : List Nat) (p : Nat) (m : p ∈ hs) (n : p ∉ ss) :
    ck27ListComplete hs ss = false := by
  cases h : ck27ListComplete hs ss
  · rfl
  · simp [ck27ListComplete, List.all_eq_true] at h
    exact absurd (h p m) n

/-- 第36条"内"含本数：收到通知后第5个工作日报送仍按时，第6个逾期；第23条第10个、第30条第15个同理。 -/
theorem ck27_clock_edges :
    let cal := List.replicate 40 true
    (inspectionClocks cal ⟨0, 5, 0, 10, 0, 15⟩) = (some true, some true, some true) ∧
    (inspectionClocks cal ⟨0, 6, 0, 11, 0, 16⟩) = (some false, some false, some false) := by decide

/-! ## 27号文第27条：拒绝检查的处罚衔接到法第71、77条 -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive RefusalConsequence where
  | purchaserSide (l : Formal.ContestCore.Liab)
  | supplierSide (e : SupplierEffect)
  | manual
  deriving Repr, DecidableEq

/-- 第27条第三款：采购人、代理机构拒绝检查 → 法第71条（警告、可并处10万元以下罚款等，
条例第66条）；供应商 → 法第77条（千分之五至十罚款、列入不良记录、一至三年禁入；第（六）项
不导致中标成交无效）；评审专家及其他相关单位、个人不在第27条第三款之列 → 人工核对候选依据
（69号令第25条（一）责令限期改正、警告，见 `Formal.ContestSpecial.refusalLaw`），不是"无依据"。 -/
@[legal_model] def ck27RefusalConsequence (p : InspectedParty) (gain : Nat) (serious crime : Bool) :
    RefusalConsequence :=
  match p with
  | .buyer => match Formal.ContestCore.liab71 .buyer with | some l => .purchaserSide l | none => .manual
  | .agency => match Formal.ContestCore.liab71 .agency with | some l => .purchaserSide l | none => .manual
  | .supplier => .supplierSide (supplier [.obstructInspection] {} gain serious crime)
  | _ => .manual

theorem ck27_refusal_consistent_with_basis (p : InspectedParty) (g : Nat) (s c : Bool) :
    (ck27RefusalConsequence p g s c = .manual) ↔ refusalBasis p = none := by
  cases p <;> simp [ck27RefusalConsequence, refusalBasis, Formal.ContestCore.liab71]

theorem ck27_agency_refusal_fine_cap :
    ck27RefusalConsequence .agency 0 false false =
      .purchaserSide ⟨true, true, .optionalCap 100000, [.supervisor, .otherDirect], true, false⟩ := by
  decide

/-- 供应商拒绝检查：罚款档千分之五至十、列名、禁入一至三年，但中标成交不因此无效。 -/
theorem ck27_supplier_refusal_effect (g : Nat) (s c : Bool) :
    ∃ e, ck27RefusalConsequence .supplier g s c = .supplierSide e ∧
      e.fine = .fiveToTen ∧ e.listed = true ∧ e.exclusion = some exclusionYears ∧ e.invalid = false := by
  refine ⟨_, rfl, ?_⟩
  simp [supplier, attractsBand, directInvalid, failedNotice]

/-! ## 27号文第30条：省级报告与全国报告 -/

/-- 第30条：报送检查工作报告的是**省级**财政部门。 -/
@[legal_model] def ck27ProvincialReporter (l : GovLevel) : Bool := decide (l = .provincial)

/-- 财政部汇总"各地区"：全国报告须覆盖每一个省份的报告，且不早于其中任何一份。 -/
@[legal_model] def ck27NationalReport (provinces : List Nat) (reports : List (Nat × Nat)) (nationalYmd : Nat) : Bool :=
  provinces.all (fun p => reports.any (·.1 == p)) && reports.all (·.2 ≤ nationalYmd)

theorem ck27_reporter_only_province (l : GovLevel) :
    ck27ProvincialReporter l = true ↔ l = .provincial := by simp [ck27ProvincialReporter]

/-- 反向检验：缺一个省的报告，或早于某省报告就出全国报告，都不成立。 -/
theorem ck27_national_report_checks :
    ck27NationalReport [1, 2] [(1, 20260110)] 20260201 = false ∧
    ck27NationalReport [1, 2] [(1, 20260110), (2, 20260301)] 20260201 = false ∧
    ck27NationalReport [1, 2] [(1, 20260110), (2, 20260120)] 20260201 = true := by decide

/-! ## 27号文第36条：以上、内、以下、超过 -/

/-- "以上"包括本数。 -/
@[legal_model] def ck27AtLeast (n x : Nat) : Bool := decide (n ≤ x)
/-- "以下"不包括本数。 -/
@[legal_model] def ck27Under (n x : Nat) : Bool := decide (x < n)
/-- "超过"不包括本数。 -/
@[legal_model] def ck27Over (n x : Nat) : Bool := decide (n < x)
/-- "内"包括本数。 -/
@[legal_model] def ck27Within (limit elapsed : Nat) : Bool := decide (elapsed ≤ limit)

/-- 第7条四项都用"以上"。 -/
theorem ck27_annual_uses_art36 (p : Portfolio) :
    annualTest p = (p.independent && (ck27AtLeast 50 p.centralProvincialClients ||
      ck27AtLeast 150 p.centralProvincialProjects || ck27AtLeast 1500000000 p.totalYuan ||
      ck27AtLeast 50 p.fullTimeAtYearEnd)) := by
  simp [annualTest, ck27AtLeast, Bool.or_assoc]

/-- 第8条"X以上、Y以下"：下限含本数、上限不含。 -/
theorem ck27_middle_uses_art36 (lo v hi : Nat) : middle lo v hi = (ck27AtLeast lo v && ck27Under hi v) := by
  simp [middle, ck27AtLeast, ck27Under]

/-- 第12条两处"超过"。 -/
theorem ck27_discretion_uses_art36 (a b : Nat) :
    regionalDiscretion a b = (ck27Over 10 a || ck27Over 30 b) := by
  simp [regionalDiscretion, ck27Over]

/-- 第22、23、30条的"内"。 -/
theorem ck27_clock_uses_art36 (cal : Calendar) (s f n : Nat) :
    onWorkTime cal s f n =
      (elapsedWork cal s f).map (fun e => ck27Within n e && (decide (e < n) || cal[f]?.getD false)) := by
  unfold onWorkTime
  cases elapsedWork cal s f with
  | none => rfl
  | some e =>
    simp only [Option.map, withinWorkDays, ck27Within]
    rcases Nat.lt_trichotomy e n with h | h | h
    · simp [h, Nat.le_of_lt h]
    · subst h; simp
    · rw [decide_eq_false (by omega : ¬ e < n), decide_eq_false (by omega : ¬ e ≤ n),
        (beq_eq_false_iff_ne).mpr (by omega : e ≠ n)]
      simp

/-- 第7、8条同一指标：上档"以上"与下档"以下"在同一个数衔接，既不重叠也不留空：
任一数值恰落在"≥上限""[下限, 上限)""<下限"三者之一。 -/
theorem ck27_indicator_trichotomy (lo hi v : Nat) (h : lo ≤ hi) :
    (ck27AtLeast hi v = true ∧ middle lo v hi = false ∧ ck27Under lo v = false) ∨
    (ck27AtLeast hi v = false ∧ middle lo v hi = true ∧ ck27Under lo v = false) ∨
    (ck27AtLeast hi v = false ∧ middle lo v hi = false ∧ ck27Under lo v = true) := by
  simp only [ck27AtLeast, ck27Under, middle, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem ck27_tier_edges :
    ck27Tier ⟨true, 50, 0, 0, 0⟩ = .annual ∧ ck27Tier ⟨true, 49, 0, 0, 0⟩ = .triennial ∧
    ck27Tier ⟨true, 20, 0, 0, 0⟩ = .triennial ∧ ck27Tier ⟨true, 19, 0, 0, 0⟩ = .other ∧
    ck27Tier ⟨false, 50, 0, 0, 0⟩ = .other := by decide

end RuleGauge.Deepen.Inspection

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.Inspection

@[legal_model] def ruleCK2003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 3, "条文"⟩,
      "代理机构的名录登记、从业管理、信用评价及监督检查适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "名录从业信用检查的主体入口"
    scopeNote := "仅剩判断：具体业务属于四类事项中的哪一类（事实定性）" }
  (
    @RuleGauge.Deepen.Inspection.ck2MatterOf,
    @RuleGauge.Deepen.Inspection.ck2Applies)

@[legal_model] def ruleCK2004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 4, "条文"⟩,
      "各级人民政府财政部门（以下简称财政部门）依法对代理机构从事政府采购代理业务进行监督管理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政有权监督检查"
    scopeNote := "仅剩判断：监督管理是否\"依法\"、所涉业务是否属政府采购代理业务；2号文不设层级下限，27号文年度检查限县级以上（ck2_vs_ck27_level_floor）" }
  @RuleGauge.Deepen.Inspection.ck2MaySupervise

@[legal_model] def ruleCK2006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 6, "条文"⟩,
      "代理机构实行名录登记管理。省级财政部门依托中国政府采购网省级分网（以下简称省级分网）建立政府采购代理机构名录（以下简称名录）。名录信息全国共享并向社会公开。"⟩
    methods := [.literal, .systematic]
    conclusion := "申请名录登记"
    scopeNote := "仅剩判断：名录是否实际全国共享并向社会公开（系统运行事实）" }
  (
    @RuleGauge.Deepen.Inspection.ck2RegistryBuilder,
    @RuleGauge.Deepen.Inspection.ck2NationalRegistry,
    @RuleGauge.Deepen.Inspection.ck2LocalView)

@[legal_model] def ruleCK2007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 7, "条文"⟩,
      "代理机构应当通过工商登记注册地（以下简称注册地）省级分网填报以下信息申请进入名录，并承诺对信息真实性负责：（一）代理机构名称、统一社会信用代码、办公场所地址、联系电话等机构信息；（二）法定代表人及专职从业人员有效身份证明等个人信息；（三）内部监督管理制度；（四）在自有场所组织评审工作的，应当提供评审场所地址、监控设备设施情况；（五）省级财政部门要求提供的其他材料。登记信息发生变更的，代理机构应当在信息变更之日起10个工作日内自行更新。"⟩
    methods := [.literal, .systematic]
    conclusion := "注册地填报材料及变化后十工作日更新"
    scopeNote := "仅剩判断：登记信息是否真实；第（五）项省级财政部门要求的其他材料由地方文件确定，作外部输入" }
  (
    @RuleGauge.Deepen.Inspection.ck2PersonnelProved,
    @RuleGauge.Deepen.Inspection.ck2FileComplete)

@[legal_model] def ruleCK2008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 8, "条文"⟩,
      "代理机构登记信息不完整的，财政部门应当及时告知其完善登记资料;代理机构登记信息完整清晰的，财政部门应当及时为其开通相关政府采购管理交易系统信息发布、专家抽取等操作权限。"⟩
    methods := [.literal, .systematic]
    conclusion := "资料不完整完善和完整清晰开通"
    scopeNote := "仅剩判断：告知与开通是否\"及时\"、登记信息是否\"清晰\"；\"等操作权限\"只列原文点名的信息发布、专家抽取" }
  @RuleGauge.Deepen.Inspection.ck2Permissions

@[legal_model] def ruleCK2009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 9, "条文"⟩,
      "代理机构在其注册地省级行政区划以外从业的，应当向从业地财政部门申请开通政府采购管理交易系统相关操作权限，从业地财政部门不得要求其重复提交登记材料，不得强制要求其在从业地设立分支机构。"⟩
    methods := [.literal, .systematic]
    conclusion := "跨省申请开通不得要求重复材料或设分支"
    scopeNote := "仅剩判断：从业地的要求是否构成\"重复提交\"\"强制要求设立分支\"；原 localAccess 把\"机构未申请\"与\"财政部门违规\"合成一个 false，新函数分开归责" }
  @RuleGauge.Deepen.Inspection.ck2AwayAccess

@[legal_model] def ruleCK2015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 15, "条文"⟩,
      "代理费用可以由中标、成交供应商支付，也可由采购人支付。由中标、成交供应商支付的，供应商报价应当包含代理费用。代理费用超过分散采购限额标准的，原则上由中标、成交供应商支付。代理机构应当在采购文件中明示代理费用收取方式及标准，随中标、成交结果一并公开本项目收费情况，包括具体收费标准及收费金额等。"⟩
    methods := [.literal, .systematic]
    conclusion := "报价内含披露与超过限额的原则支付人分离"
    scopeNote := "仅剩判断：超过限额仍由采购人支付是否有正当理由（\"原则上\"，只标偏离不判违法）；分散采购限额标准按地方规定作外部输入" }
  (
    @RuleGauge.Deepen.Inspection.ck2FeePayerAllowed,
    @RuleGauge.Deepen.Inspection.ck2FeeLawful,
    @RuleGauge.Deepen.Inspection.ck2FeePresumptionDeparture)

@[legal_model] def ruleCK2016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 16, "条文"⟩,
      "采购人和代理机构在委托代理协议中约定由代理机构负责保存采购文件的，代理机构应当妥善保存采购文件，不得伪造、变造、隐匿或者销毁采购文件。采购文件的保存期限为从采购结束之日起至少十五年。采购文件可以采用电子档案方式保存。采用电子档案方式保存采购文件的，相关电子档案应当符合《中华人民共和国档案法》《中华人民共和国电子签名法》等法律法规的要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "约定保管至少十五年和电子档合规"
    scopeNote := "仅剩判断：保存是否\"妥善\"、有无伪造变造隐匿销毁（事实）、电子档案是否符合档案法和电子签名法；十五年按民法典第201、202条算到期日" }
  @RuleGauge.Deepen.Inspection.ck2MayDispose

@[legal_model] def ruleCK2017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 17, "条文"⟩,
      "财政部门负责组织开展代理机构综合信用评价工作。采购人、供应商和评审专家根据代理机构的从业情况对代理机构的代理活动进行综合信用评价。综合信用评价结果应当全国共享。"⟩
    methods := [.literal, .systematic]
    conclusion := "三类评价主体"
    scopeNote := "仅剩判断：评价是否\"根据从业情况\"作出、评价结果是否实际全国共享"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 18, "条文"⟩,
      "采购人、评审专家应当在采购活动或评审活动结束后5个工作日内，在政府采购信用评价系统中记录代理机构的职责履行情况。供应商可以在采购活动结束后5个工作日内，在政府采购信用评价系统中记录代理机构的职责履行情况。代理机构可以在政府采购信用评价系统中查询本机构的职责履行情况，并就有关情况作出说明。"⟩, .relatedProvision, "五工作日不同起点和供应商可评价"⟩] }
  (
    @RuleGauge.Deepen.Inspection.ck2CreditRole,
    @RuleGauge.Deepen.Inspection.raterParty)

@[legal_model] def ruleCK2022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 22, "条文"⟩,
      "受到财政部门禁止代理政府采购业务处罚的代理机构，应当及时停止代理业务，已经签订委托代理协议的项目，按下列情况分别处理：（一）尚未开始执行的项目，应当及时终止委托代理协议；（二）已经开始执行的项目，可以终止的应当及时终止，确因客观原因无法终止的应当妥善做好善后工作。"⟩
    methods := [.literal, .systematic]
    conclusion := "禁业处罚后停办终止或善后"
    scopeNote := "仅剩判断：停止与终止是否\"及时\"、是否\"确因客观原因无法终止\"、善后是否\"妥善\"；禁业期起算日（处罚生效日）外部输入" }
  (
    @RuleGauge.Deepen.Inspection.ck2BarPlan,
    @RuleGauge.Deepen.Inspection.ck2BarYearsValid,
    @RuleGauge.Deepen.Inspection.ck2NewMandateDuringBar)

@[legal_model] def ruleCK2023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 23, "条文"⟩,
      "代理机构及其工作人员违反政府采购法律法规的行为，依照政府采购法律法规进行处理；涉嫌犯罪的，依法移送司法机关处理。代理机构的违法行为给他人造成损失的，依法承担民事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "民事责任与禁业裁量分开"
    scopeNote := "仅剩判断：违法行为事实、是否\"涉嫌犯罪\"、损失及因果关系" }
  @RuleGauge.Deepen.Inspection.ck2Art23Routes

@[legal_model] def ruleCK2024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 24, "条文"⟩,
      "财政部门工作人员在代理机构管理中存在滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照《中华人民共和国政府采购法》《中华人民共和国公务员法》《中华人民共和国行政监察法》《中华人民共和国政府采购法实施条例》等国家有关规定追究相关责任；涉嫌犯罪的，依法移送司法机关处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政失职涉嫌犯罪移送"
    scopeNote := "仅剩判断：是否滥用职权、玩忽职守、徇私舞弊，是否涉嫌犯罪；责任种类按所引各法另定" }
  @RuleGauge.Deepen.Inspection.ck2Art24Routes

@[legal_model] def ruleCK27003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 3, "条文"⟩,
      "财政部负责组织、指导、统筹全国代理机构监督检查工作，建立健全部门协同、央地联动、社会参与的代理机构监督检查工作机制，并对开展中央政府采购业务的代理机构实施检查。省级财政部门按照统一部署，统筹负责本地区的代理机构监督检查工作，省级、市级、县级财政部门分别对开展本级政府采购业务的代理机构实施检查。"⟩
    methods := [.literal, .systematic]
    conclusion := "各级财政部门只查本级业务，多层级业务由各级分别检查"
    scopeNote := "仅剩判断：业务属于哪一级（事实）、省级\"统筹\"的具体分工；空档：财政部检查后只免注册地省级，外省和注册地市县是否仍各查本级业务原文未说（ck27_ministry_check_leaves_others）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 7, "条文"⟩,
      "对符合下列条件之一的具有独立法人资格的代理机构，原则上每年检查一次，由财政部或工商登记注册所在地的省级财政部门统筹实施。财政部检查的代理机构，其工商登记注册所在地的省级财政部门当年不再检查。（一）上年度为50家以上中央及省级预算单位开展政府采购业务的代理机构；（二）上年度代理150个以上中央及省级政府采购项目的代理机构；（三）上年度代理政府采购项目中标成交金额累计在15亿元以上的代理机构；（四）上年末登记备案政府采购专职从业人员数量为50人以上的代理机构。"⟩, .relatedProvision, "四项年度标准及财政部已检后注册地当年不重复"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 8, "条文"⟩,
      "对符合下列条件之一的具有独立法人资格的代理机构，原则上每三年检查一次，由工商登记注册所在地的省级财政部门统筹实施。（一）上年度为20家以上、50家以下中央及省级预算单位开展政府采购业务的代理机构；（二）上年度代理50个以上、150个以下中央及省级政府采购项目的代理机构；（三）上年度代理政府采购项目中标成交金额累计在6亿元以上、15亿元以下的代理机构；（四）上年末登记备案政府采购专职从业人员数量为30人以上、50人以下的代理机构。"⟩, .relatedProvision, "四项三年档及开闭区间"⟩] }
  (
    @RuleGauge.Deepen.Inspection.ck27Tier,
    @RuleGauge.Deepen.Inspection.ck27Coordinators,
    @RuleGauge.Deepen.Inspection.ck27HomeProvinceSkips,
    @RuleGauge.Deepen.Inspection.ck27Inspectors)

@[legal_model] def ruleCK27006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 6, "条文"⟩,
      "省级财政部门对在本省（区、市）进行工商登记注册且具有独立法人资格的代理机构，归口统计其在全国范围内的执业数据信息。"⟩
    methods := [.literal, .systematic]
    conclusion := "独立法人由注册地省级财政唯一归口统计全国数据"
    scopeNote := "仅剩判断：是否具有独立法人资格、执业数据是否真实" }
  (
    @RuleGauge.Deepen.Inspection.ck27HomeStats,
    @RuleGauge.Deepen.Inspection.ck27LocalOnly)

@[legal_model] def ruleCK27007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 7, "条文"⟩,
      "对符合下列条件之一的具有独立法人资格的代理机构，原则上每年检查一次，由财政部或工商登记注册所在地的省级财政部门统筹实施。财政部检查的代理机构，其工商登记注册所在地的省级财政部门当年不再检查。（一）上年度为50家以上中央及省级预算单位开展政府采购业务的代理机构；（二）上年度代理150个以上中央及省级政府采购项目的代理机构；（三）上年度代理政府采购项目中标成交金额累计在15亿元以上的代理机构；（四）上年末登记备案政府采购专职从业人员数量为50人以上的代理机构。"⟩
    methods := [.literal, .systematic]
    conclusion := "四项年度标准及财政部已检后注册地当年不重复"
    scopeNote := "仅剩判断：\"原则上\"每年一次的偏离是否正当、记录归属哪个项目和包、采购人是否中央或省级预算单位；第35条\"检查当期\"按第7条\"上年度\"理解"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 8, "条文"⟩,
      "对符合下列条件之一的具有独立法人资格的代理机构，原则上每三年检查一次，由工商登记注册所在地的省级财政部门统筹实施。（一）上年度为20家以上、50家以下中央及省级预算单位开展政府采购业务的代理机构；（二）上年度代理50个以上、150个以下中央及省级政府采购项目的代理机构；（三）上年度代理政府采购项目中标成交金额累计在6亿元以上、15亿元以下的代理机构；（四）上年末登记备案政府采购专职从业人员数量为30人以上、50人以下的代理机构。"⟩, .relatedProvision, "四项三年档及开闭区间"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 35, "条文"⟩,
      "本办法第七条、第八条所称政府采购项目为检查当期内已产生中标成交结果的项目。政府采购项目有分包或多次采购过程（废标、中止、重新采购）的，按一个项目计算。"⟩, .relatedProvision, "仅第7和8条已产生结果项目按项目去重"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 10, "条文"⟩,
      "对新登记的代理机构，自首次代理政府采购业务起，原则上前两年内至少检查一次，此后每五年检查一次，如符合本办法第七条、第八条、第九条规定的，按照前述规定执行。"⟩, .relatedProvision, "新登记从首次业务起前两年及后续"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 11, "条文"⟩,
      "对本办法第七条、第八条、第九条、第十条规定情形之外的代理机构，原则上每五年检查一次。"⟩, .relatedProvision, "未落入其他规则的五年档"⟩] }
  (
    @RuleGauge.Deepen.Inspection.ck27InYear,
    @RuleGauge.Deepen.Inspection.ck27Projects,
    @RuleGauge.Deepen.Inspection.ck27LotAmounts,
    @RuleGauge.Deepen.Inspection.ck27Amount,
    @RuleGauge.Deepen.Inspection.ck27Clients,
    @RuleGauge.Deepen.Inspection.ck27StaffAt,
    @RuleGauge.Deepen.Inspection.ck27Portfolio,
    @RuleGauge.Deepen.Inspection.ck27ToAwardRecord,
    @RuleGauge.Deepen.Inspection.ck27DueBy)

@[legal_model] def ruleCK27009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 9, "条文"⟩,
      "财政部门应当将存在下列情形的代理机构列为当年重点检查对象。（一）已开展政府采购业务，未按照要求进行名录登记的；（二）检查前一年开展的政府采购业务被投诉举报且查证属实达到三次以上的；（三）检查前三年因政府采购执业行为受到两次以上行政处罚的；（四）存在重大违法违规线索的。"⟩
    methods := [.literal, .systematic]
    conclusion := "无登记经营及查实次数处罚次数重大线索"
    scopeNote := "仅剩判断：投诉举报是否\"查证属实\"、处罚是否\"因政府采购执业行为\"、线索是否\"重大\"、\"检查前一年/前三年\"按日历年度还是滚动期间（代码取日历年度）、先开展业务后补登记是否也算\"未按照要求登记\"" }
  (
    @RuleGauge.Deepen.Inspection.ck27Unregistered,
    @RuleGauge.Deepen.Inspection.ck27Evidence,
    @RuleGauge.Deepen.Inspection.ck27PriorityAt)

@[legal_model] def ruleCK27010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 10, "条文"⟩,
      "对新登记的代理机构，自首次代理政府采购业务起，原则上前两年内至少检查一次，此后每五年检查一次，如符合本办法第七条、第八条、第九条规定的，按照前述规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "新登记从首次业务起前两年及后续"
    scopeNote := "仅剩判断：首次代理业务日期（事实）、\"新登记\"是否限于本办法施行后登记、\"原则上\"的偏离；已登记尚未首次代理业务的机构适用第10条（未起算）还是第11条五年兜底，原文未明：默认待人工，`.art11Fallback` 按五年" }
  (
    @RuleGauge.Deepen.Inspection.ck27Phase,
    @RuleGauge.Deepen.Inspection.ck27FirstWindowMet,
    @RuleGauge.Deepen.Inspection.ck27DueByR)

@[legal_model] def ruleCK27011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 11, "条文"⟩,
      "对本办法第七条、第八条、第九条、第十条规定情形之外的代理机构，原则上每五年检查一次。"⟩
    methods := [.literal, .systematic]
    conclusion := "未落入其他规则的五年档"
    scopeNote := "仅剩判断：\"原则上\"每五年一次的偏离是否正当" }
  @RuleGauge.Deepen.Inspection.ck27CycleYears

@[legal_model] def ruleCK27012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 12, "条文"⟩,
      "对于符合本办法第七条规定的代理机构数量超过10家，或者符合第八条规定的代理机构数量超过30家的，省级财政部门可结合工作实际、检查力量等情况，统筹确定检查频次和检查数量。"⟩
    methods := [.literal, .systematic]
    conclusion := "严格超过10或30家有统筹空间"
    scopeNote := "仅剩判断：结合\"工作实际、检查力量\"确定的频次和数量" }
  (
    @RuleGauge.Deepen.Inspection.ck27ProvinceCounts,
    @RuleGauge.Deepen.Inspection.ck27ProvinceDiscretion)

@[legal_model] def ruleCK27017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 17, "条文"⟩,
      "对评审活动应当重点检查是否存在下列违法违规行为：（一）未按规定组建评审委员会；（二）未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审；（三）在评审活动中发表倾向性言论，影响政府采购公平公正；（四）评审现场管理不规范，未采取必要的通讯设备管理措施；（五）未按规定对评审活动进行录音录像；（六）泄露评审文件、评审情况。"⟩
    methods := [.literal, .systematic]
    conclusion := "评审六项检查"
    scopeNote := "仅剩判断：评审委员会组建是否合规、是否独立评审、是否发表倾向性言论、现场管理是否规范、是否泄露；第（五）项录音录像已按2号文第14条全程覆盖计算" }
  @RuleGauge.Deepen.Inspection.ck27RecordingFinding

@[legal_model] def ruleCK27022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 22, "条文"⟩,
      "财政部门按照本办法的规定确定被检查的代理机构名单，向代理机构送达检查通知书。代理机构自收到检查通知书之日起5个工作日内，按要求报送其在检查当期内代理的所有政府采购项目清单。"⟩
    methods := [.literal, .systematic]
    conclusion := "首次通知收到后五工作日项目清单"
    scopeNote := "仅剩判断：收到通知书的日期（事实）、报送是否符合通知书的\"要求\"、检查当期代理了哪些项目（事实）" }
  @RuleGauge.Deepen.Inspection.ck27ListComplete

@[legal_model] def ruleCK27027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 27, "条文"⟩,
      "检查中发现代理机构存在违法违规行为的，由财政部门按照《中华人民共和国政府采购法》及其实施条例等有关规定作出处理处罚。同时，延伸检查中发现采购人、评审专家、供应商存在违法违规行为的，由财政部门依法作出处理处罚。检查中发现国家公职人员涉嫌违法违规的，移送纪检监察机关处理。检查中发现涉嫌犯罪的，依法移送有关机关处理。采购人、代理机构、供应商拒绝监督检查的，由财政部门按照《中华人民共和国政府采购法》有关规定作出处理处罚。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政处罚、纪检监察、司法移送并存及拒检处罚依据"
    scopeNote := "仅剩判断：是否构成\"拒绝\"检查、是否涉嫌违法犯罪、罚款在法第71条（条例第66条10万元以下）或法第77条档内的具体数额；评审专家等拒绝检查：69号令第25条（一）是否适用未核定时交人工，核定适用后进财政部门处罚（责令限期改正、警告）" }
  @RuleGauge.Deepen.Inspection.ck27RefusalConsequence

@[legal_model] def ruleCK27030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 30, "条文"⟩,
      "省级财政部门在处理处罚结束后的15个工作日内，汇总本地区检查情况及处理处罚信息，撰写检查工作报告报送财政部。财政部汇总各地区检查情况及处理处罚信息，形成全国检查工作报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "处理处罚结束后十五工作日省级报告"
    scopeNote := "仅剩判断：处理处罚何时\"结束\"（事实）、报告内容是否完整" }
  (
    @RuleGauge.Deepen.Inspection.ck27ProvincialReporter,
    @RuleGauge.Deepen.Inspection.ck27NationalReport)

@[legal_model] def ruleCK27036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 36, "条文"⟩,
      "本办法所称的“以上”、“内”，包括本数；所称的“以下”、“超过”，不包括本数。"⟩
    methods := [.literal, .systematic]
    conclusion := "第7至12条以上含本数以下和超过不含本数"
    scopeNote := "仅剩判断：无；只在27号文内适用" }
  (
    @RuleGauge.Deepen.Inspection.ck27AtLeast,
    @RuleGauge.Deepen.Inspection.ck27Under,
    @RuleGauge.Deepen.Inspection.ck27Over,
    @RuleGauge.Deepen.Inspection.ck27Within)

end RuleGauge.Sources.Deepen.Inspection

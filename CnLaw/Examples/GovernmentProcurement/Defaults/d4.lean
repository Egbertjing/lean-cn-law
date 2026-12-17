-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Basics
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.ContestLaw
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.ContestRules
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Experts
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Inspection
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Contract

/-! 律师核对清单第63–92条：律师确认前代码先按建议口径给结论（待律师确认）。

每条至少一个定理证明默认口径下的结论（用清单里的例子）；有开关的条目再证明切到另一读法后
得到另一结论。甲类（代码早已只有一种结论）只把当前默认结论钉住。 -/
namespace RuleGauge.Defaults.d4

open RuleGauge.Contest

/-! ## 第63条：计划单列市辖区用哪个省级分网（丙） -/

/-- 默认：计划单列市辖区用计划单列市分网，监管部门正是本级的计划单列市财政部门。 -/
theorem d63_plan_city_default (p c : Nat) :
    Deepen.Basics.siteForD ⟨p, some c⟩ = some (.plan c) ∧
    Deepen.Basics.siteSupervisor (.plan c) = .plan c := ⟨rfl, rfl⟩

/-- 切开关：用所属省分网，或回到原来的待定。 -/
theorem d63_switch (p c : Nat) :
    Deepen.Basics.siteForD ⟨p, some c⟩ .province = some (.prov p) ∧
    Deepen.Basics.siteForD ⟨p, some c⟩ .undecided = none := by
  simp [Deepen.Basics.siteForD, Deepen.Basics.siteFor, Deepen.Basics.siteCandidates]

/-- 不在计划单列市辖区时三种读法一致，都是所属省分网。 -/
theorem d63_ordinary (p : Nat) (r : Deepen.Basics.SiteReading) :
    Deepen.Basics.siteForD ⟨p, none⟩ r = some (.prov p) := by
  cases r <;> rfl

/-! ## 第64条：单独的装修、拆除、修缮（撤回"冲突"：两个定义管两件事） -/

/-- 与新建、改建、扩建无关的单独修缮、装修、拆除是政府采购工程（法第2条）；它不是条例第7条第2款
"前款所称工程"，招标时不转招标投标法。没有开关：两个定义回答的是两个不同的问题。 -/
theorem d64_standalone_is_works (a : Deepen.Basics.WorksAct)
    (h : a = .decorate ∨ a = .demolish ∨ a = .repair) :
    Deepen.Basics.worksFor .gplScope false a = some true ∧
    Deepen.Basics.worksFor .bidLawRouting false a = some false := by
  rcases h with rfl | rfl | rfl <;> decide

/-- 定采购对象类别时"相关与否"不影响结论。 -/
theorem d64_related_irrelevant (r : Bool) (a : Deepen.Basics.WorksAct) :
    Deepen.Basics.worksFor .gplScope r a = Deepen.Basics.gplWorks a := rfl

/-! ## 第65条：地方大额项目只发省级分网（改：分网不算国务院财政部门指定媒体） -/

/-- 默认（复核 r1 第3节后改，135号二（三））：地方600万元项目只发省级分网，条例第8条第2款要等分网推送到
总网才满足（推送是分网的义务，第113条）；只发总网仍不合101号第8条；两处都有即满足。切 `true` 得旧结论。 -/
theorem d65_subsite_awaits_push (n : Publication.Stamp) (b t : Nat) (h : t ≤ b) :
    Deepen.Basics.localPublishedD ⟨none, some n, []⟩ b t = false ∧
    Deepen.Basics.localPublishedD ⟨some n, none, []⟩ b t = false ∧
    Deepen.Basics.localPublishedD ⟨some n, some n, []⟩ b t = true ∧
    Deepen.Basics.localPublishedD ⟨none, some n, []⟩ b t true = true := by
  simp [Deepen.Basics.localPublishedD, Deepen.Basics.localPublished, Publication.properChannel,
    Route.published, Route.mediumDue, h]

/-! ## 第66条：代理机构向评标委员会行贿（丙） -/

theorem d66_agency_panel_covered :
    Deepen.Basics.briberyCoveredD .agency .tenderPanel = some true ∧
    Deepen.Basics.briberyCoveredD .agency .tenderPanel .namedOnly = none := by decide

/-- 默认口径不扩到供应商、代理机构以外的主体。 -/
theorem d66_other_givers (t : Party.Target) :
    Deepen.Basics.briberyCoveredD .buyer t = none ∧ Deepen.Basics.briberyCoveredD .other t = none := by
  constructor <;> rfl

/-! ## 第67条：应公布的采购结果未公布（乙） -/

/-- 默认（法第75条）：不警告、不罚款；切到条例第68条（二）：警告，罚款至10万。 -/
theorem d67_result_law75 :
    Deepen.ContestLaw.resultSanction63D = (false, .none) ∧
    Deepen.ContestLaw.resultSanction63D .reg68 = (true, .optionalCap 100000) := by
  constructor <;> rfl

/-! ## 第68条：指定供应商——三部规范没有罚则；行政机关滥用行政权力指定的走反垄断法 -/

/-- 三部规范内：只有禁止，无论是否拒不改正、情节是否严重、是否涉嫌犯罪，都没有处理后果。
这只是本项目定义的计算结果；行政机关或授权组织滥用行政权力指定的，按反垄断法第61条由上级机关
责令改正、处分责任人员（`d68_admin_power`，review3 r5 #5）。 -/
theorem d68_no_sanction (r s c : Bool) :
    publicAction .designatedSupplier r s c = .prohibited := rfl

theorem d68_admin_power :
    Deepen.ContestLaw.designation64D .adminPower = .superiorCorrectsDiscipline ∧
    Deepen.ContestLaw.designation64D .other = .prohibitedOnly :=
  Deepen.ContestLaw.designation64_admin_power

/-! ## 第69条：没有合格候选人；部分履行（第（二）问甲，部分履行丙） -/

/-- 当前默认：已确定中标人而没有合格候选人的，按条例第71条重新开展采购，不再另定。 -/
theorem d69_no_candidate_restart (l : Bool) :
    outcome .named false l = .invalidateRestart ∧ outcome .signed false l = .rescindRestart := by
  constructor <;> rfl

/-- 默认：部分履行的合同，未履行部分撤销并另定（或重来），已履行部分有损失的赔偿；
切到另一读法回到待评估。 -/
theorem d69_partial_split :
    Deepen.ContestRules.outcomePartialD true true = [.rescindReplace, .damagesRoute] ∧
    Deepen.ContestRules.outcomePartialD false false = [.rescindRestart, .performedNoLoss] ∧
    Deepen.ContestRules.outcomePartialD true true .assess = [.assessRemainder] := by decide

/-- 默认口径下部分履行永远不落到待评估。 -/
theorem d69_partial_never_pending (a l : Bool) :
    Outcome.assessRemainder ∉ Deepen.ContestRules.outcomePartialD a l := by
  cases a <;> cases l <;> decide

/-! ## 第70条：部门集中采购项目擅自自行采购（甲） -/

/-- 当前默认：违反法第18条，但不触发法第74条（停止拨款），无明文不另加后果。 -/
theorem d70_departmental_no74 :
    Route.organized .departmental false false .self = false ∧
    Deepen.ContestLaw.trigger74 .departmental false false .self = false := by decide

/-! ## 第71条：代理机构罚款上限（甲） -/

/-- 当前默认：条例第68条列名的行为按法第71条（上限10万，行政法规优先于规章）；只在87号令第78条
列名的行为按3万/1万。 -/
theorem d71_caps :
    (officeEffect .agent .improperExpert 0 false false).map OfficeEffect.fine =
      some (.optionalCap 100000) ∧
    (officeEffect .agent .other87 0 false false).map OfficeEffect.fine = some (.optionalCap 10000) :=
  ⟨rfl, rfl⟩

/-! ## 第72条：民事责任范围（乙） -/

/-- 默认：违反法第76条造成损失也承担民事责任；切到只按列名，不承担。 -/
theorem d72_civil_general :
    Deepen.ContestLaw.civilD (.law 76) true true = true ∧
    Deepen.ContestLaw.civilD (.law 74) true true = true ∧
    Deepen.ContestLaw.civilD (.law 76) true true .listed = false := by decide

/-- 默认口径下，没有损失或没有因果关系仍不承担。 -/
theorem d72_needs_loss (b : Deepen.ContestLaw.Basis) (c : Bool) :
    Deepen.ContestLaw.civilD b false c = false ∧ Deepen.ContestLaw.civilD b c false = false := by
  cases c <;> simp [Deepen.ContestLaw.civilD]

/-- 默认口径覆盖另一读法：列名范围内承担的，默认也承担。 -/
theorem d72_wider (b : Deepen.ContestLaw.Basis) (l c : Bool)
    (h : Deepen.ContestLaw.civilD b l c .listed = true) : Deepen.ContestLaw.civilD b l c = true := by
  cases b <;> cases l <;> cases c <;>
    simp_all [Deepen.ContestLaw.civilD, Deepen.ContestLaw.civil79, Deepen.ContestLaw.civil80]

/-! ## 第73条、第76条：条例第71条的两处补位（乙） -/

/-- 两个开关都取另一读法时与原来的 `supervise` 完全一致。 -/
theorem d73_d76_switch_back (v : Irregularity) (p : Phase) (a : Alternatives) (l : Bool) :
    Deepen.ContestRules.superviseD v p a l .order87Only .noThreshold = supervise v p a l := by
  simp [Deepen.ContestRules.superviseD, supervise]

/-- 第73条默认：87号令违法行为、中标依法被认定无效，补用条例第71条第2款（这里另定中标人）；
只看87号令第79条则无处理路径。 -/
theorem d73_invalidity_filled :
    Deepen.ContestRules.superviseD
        { order87Art77or78 := true, corrected := true, invalidBySeparateRule := true } .named
        ⟨[1, 2, 3], 3, 1, [2], []⟩ false = some .invalidateReplace ∧
    Deepen.ContestRules.superviseD
        { order87Art77or78 := true, corrected := true, invalidBySeparateRule := true } .named
        ⟨[1, 2, 3], 3, 1, [2], []⟩ false .order87Only = none := by decide

/-- 第76条默认：合格供应商不到法定数量（3家中只有2家）时不另定，重新开展采购；
按条例第71条字面（不设门槛）则另定。 -/
theorem d76_threshold_applies :
    Deepen.ContestRules.superviseD { article71or72 := true, remainingImpact := .possible } .named
        ⟨[1, 2], 3, 1, [2], []⟩ false = some .invalidateRestart ∧
    Deepen.ContestRules.superviseD { article71or72 := true, remainingImpact := .possible } .named
        ⟨[1, 2], 3, 1, [2], []⟩ false .reg71 .noThreshold = some .invalidateReplace := by decide

/-- 第76条默认口径下，监督处理与投诉处理（`resolve`）对另定中标人用同一把尺子。 -/
theorem d76_agrees_with_resolve (a : Alternatives) (l : Bool) (s : Subject)
    (hs : s = .procedure ∨ s = .result) :
    Deepen.ContestRules.superviseD { article71or72 := true, remainingImpact := .possible } .named
        a l = some (resolve s .named .possible a l) := by
  rcases hs with rfl | rfl <;>
    simp [Deepen.ContestRules.superviseD, Irregularity.triggered, resolve]

/-! ## 第74条：针对质疑答复的投诉（甲） -/

/-- 当前默认（主判定 `Contest` 已用）：基于质疑答复内容的投诉事项不算超出范围。 -/
theorem d74_reply_based_ok : withinScope [1] [2] [2] = true ∧ withinScope [1] [] [2] = false := by
  decide

/-! ## 第75条：来源存疑证据的推定（乙） -/

/-- 默认：只是来源存疑、未证实非法取得的，不列入不良记录、不禁入（驳回仍按94号令）；
证实非法取得的照常禁入；切到94号令读法则禁入。 -/
theorem d75_presumption_not_for_exclusion :
    Deepen.ContestRules.complaintDisciplineD 0 0 [] { seriousDoubt := true } = (false, none) ∧
    Deepen.ContestRules.complaintDisciplineD 0 0 [] { illegalSource := true } =
      (true, some exclusionYears) ∧
    Deepen.ContestRules.complaintDisciplineD 0 0 [] { seriousDoubt := true } .order94 =
      (true, some exclusionYears) := by decide

/-- 默认口径的禁入只来自条例第73条三种情形。 -/
theorem d75_exclusion_iff (s t : Nat) (rs : List History) (m : Misconduct) :
    (Deepen.ContestRules.complaintDisciplineD s t rs m).2 = some exclusionYears ↔
      Deepen.ContestRules.reject57 m = true := by
  cases h : Deepen.ContestRules.reject57 m <;>
    simp [Deepen.ContestRules.complaintDisciplineD, h]

/-! ## 第77条：采购人自行暂停没有截止期（甲） -/

/-- 当前默认：条例第54条的暂停不设期限，不类推94号令第28条的30日上限（该上限约束财政部门的通知）。 -/
theorem d77_no_end :
    Deepen.ContestRules.hold54 true .named = .deferSignature ∧
    Deepen.ContestRules.hold54 true .signed = .stopPerformance := ⟨rfl, rfl⟩

/-! ## 第78条：最高预算级次并列（丙） -/

/-- 默认：并列的最高级部门间按约定，否则按最先收到投诉的；切到另一读法仍待定。 -/
theorem d78_tie_rule :
    Deepen.ContestRules.authorityD (.jointDifferent (2, 10) [(2, 11), (1, 12)]) none 11 = some 11 ∧
    Deepen.ContestRules.authorityD (.jointDifferent (2, 10) [(2, 11), (1, 12)]) (some 10) 11 =
      some 10 ∧
    Deepen.ContestRules.authorityD (.jointDifferent (2, 10) [(2, 11), (1, 12)]) none 11 .undecided =
      none := by decide

/-- 原来能定的，默认口径不改。 -/
theorem d78_keeps_unique (r : Region) (o : Nat) (h : authority r = some o) (ag : Option Nat)
    (f : Nat) (rd : Deepen.ContestRules.TieReading) :
    Deepen.ContestRules.authorityD r ag f rd = some o := by
  simp [Deepen.ContestRules.authorityD, h]

/-! ## 第79条：检测费用（丙） -/

/-- 默认：财政部门自行委托的检测不向双方收费；双方都无过错时供应商垫付的不转移。
切到另一读法仍待定。 -/
theorem d79_cost_default :
    Deepen.ContestRules.costD true false false false false = .noCharge ∧
    Deepen.ContestRules.costD true true true false false = .supplierAdvance ∧
    Deepen.ContestRules.costD true false false false false .unresolved = .unresolved := by decide

/-- 默认口径下没有待定。 -/
theorem d79_never_unresolved (t q a c r : Bool) :
    Deepen.ContestRules.costD t q a c r ≠ .unresolved := by
  cases t <;> cases q <;> cases a <;> cases c <;> cases r <;> decide

/-! ## 第80条：三年前的不良记录（乙） -/

/-- 默认：申请时已超过三年的旧记录不构成解聘情形；按字面则一选聘就该解聘。 -/
theorem d80_old_record_cleared :
    Deepen.Experts.dismissalGroundD (some true) false [20100101] false 20200101 = some false ∧
    Deepen.Experts.dismissalGroundD (some true) false [20100101] false 20200101 .anyRecord =
      some true := by decide

/-- 选聘后新产生的记录照常构成解聘情形。 -/
theorem d80_new_record_counts :
    Deepen.Experts.dismissalGroundD (some true) false [20210101] false 20200101 = some true := by
  decide

/-- 默认口径的例外（review3 r6 第2条）：旧记录属受贿、提供虚假申请材料的，可能是第6条（一）
不设期限的"不良信用记录"——带记录类别的 `dismissalGroundK` 对这类旧记录返回待核，不说"不解聘"；
律师认定属不良信用记录（第6条不再满足）的，按第11条（一）解聘。 -/
theorem d80_credit_like_old_record :
    Deepen.Experts.dismissalGroundK (some true) false [(20100101, .bribe)] false 20200101 = none ∧
    Deepen.Experts.dismissalGroundK (some true) false [(20100101, .notIndependent)] false 20200101 =
      some false ∧
    Deepen.Experts.dismissalGroundK (some false) false [(20100101, .bribe)] false 20200101 =
      some true := by decide

/-! ## 第81、82条：付款主体、自行选定主体（甲；两条都只是对照，不是冲突，review3 r6 第5、6条） -/

/-- 第81条当前默认：劳务报酬与差旅是两笔钱，各按本条：目录内劳务报酬只由集中采购机构付（第23条），
异地差旅可由采购人报销（第25条）。 -/
theorem d81_two_payers :
    Formal.ContestSpecial.expertFeePayerOk true .buyer = false ∧
    Formal.ContestSpecial.expertFeePayerOk true .centre = true ∧
    Deepen.Experts.travelReimburserOk .buyer = true := by decide

/-- 第82条当前默认：代理机构只能在第17条补足时自行选定，第13条的自行选定只许采购人。 -/
theorem d82_agency_only_fill :
    Deepen.Experts.assigned .selfSelect .socialAgency = false ∧
    Deepen.Experts.assigned .fillBySelection .socialAgency = true ∧
    Deepen.Experts.assigned .selfSelect .buyer = true := by decide

/-! ## 第83条：财政部检查后的免检范围（甲） -/

/-- 当前默认：财政部检查过的机构，只免注册地省级财政部门当年对该机构的检查（不是该省免检）；
外省省级、省内市县仍查本级业务。 -/
theorem d83_only_home_province (h other city : Nat) (ne : other ≠ h) :
    Deepen.Inspection.ck27Inspectors h .annual true
        [⟨.provincial, h⟩, ⟨.provincial, other⟩, ⟨.city, city⟩] =
      [⟨.provincial, other⟩, ⟨.city, city⟩] :=
  Deepen.Inspection.ck27_ministry_check_leaves_others h other city ne

/-! ## 第84条：厂家授权作评分因素（甲） -/

/-- 当前默认：第17条不禁止把厂家授权作评分因素（只禁作资格条件）；是否构成条例第20条的差别待遇另行认定。
注意：这只是本项目 `barred17` 表格的计算结果，结论的依据是第17条文义。 -/
theorem d84_scoring_not_barred :
    Deepen.Tender.barred17 false .manufacturerDoc .scoring = false ∧
    Deepen.Tender.barred17 false .manufacturerDoc .qualification = true := by decide

/-! ## 第85条：邀请招标开标后的资格审查（甲，原丙） -/

/-- 法第36条（一）对一切招标采购都要求合格供应商不少于三家：邀请招标合格2家不得评标、3家可以评标；
开关已无作用（两种取值结果相同），与 `Abandon` 一致。 -/
theorem d85_invitation_three (r : Deepen.Tender.InvitationReading) :
    Deepen.Tender.evaluate44D false 2 r = some false ∧
    Deepen.Tender.evaluate44D false 3 r = some true := by
  cases r <;> decide

/-- 公开招标与邀请招标同一门槛。 -/
theorem d85_same_gate (q : Nat) :
    Deepen.Tender.evaluate44D false q = Deepen.Tender.evaluate44D true q := by
  simp [Deepen.Tender.evaluate44D, Deepen.Tender.evaluate44]

/-! ## 第86条：跨2017-10-01施行日的程序（丙） -/

theorem d86_act_date :
    Deepen.Tender.regimeForD 20170901 20171010 = some .order87 ∧
    Deepen.Tender.regimeForD 20170901 20170920 = some .order18 ∧
    Deepen.Tender.regimeForD 20170901 20171010 .startDate = some .order18 ∧
    Deepen.Tender.regimeForD 20170901 20171010 .undecided = none := by decide

/-- 默认口径下，不跨施行日的程序结论与原来一致。 -/
theorem d86_agrees_same_side (s a : Nat) (h : Deepen.Tender.regime s = Deepen.Tender.regime a) :
    Deepen.Tender.regimeForD s a = Deepen.Tender.regimeFor s a := by
  simp [Deepen.Tender.regimeForD, Deepen.Tender.regimeFor, h]

/-! ## 第87条：弃权、缺票（丙） -/

/-- 默认（按表达意见的票数）：5人委员会3票赞成1票反对1人弃权，认定成立；2票赞成、1票反对、2人弃权，
也成立；2比2待定。切到 `.fullPanel`（全体过半数）则2比1不成立；切到 `.undecided` 待定。 -/
theorem d87_votes_cast :
    Deepen.Tender.majorityD 3 1 5 = some true ∧ Deepen.Tender.majorityD 2 1 5 = some true ∧
    Deepen.Tender.majorityD 2 2 5 = none ∧
    Deepen.Tender.majorityD 2 1 5 .fullPanel = some false ∧
    Deepen.Tender.majorityD 3 1 5 .undecided = none := by decide

/-- 全员投票时默认口径与原来的少数服从多数一致。 -/
theorem d87_agrees_full_vote (yes no : Nat) (odd : (yes + no) % 2 = 1) :
    Deepen.Tender.majorityD yes no (yes + no) = Tender.majority yes no (yes + no) :=
  Deepen.Tender.majorityDAgreesFullVote yes no odd

/-! ## 第88条：只在招标文件写拒绝联合体（甲） -/

theorem d88_file_only_no_effect :
    Deepen.Tender.mayRefuse19 none (some false) = false ∧
    Deepen.Tender.mayRefuse19 (some false) none = true := by decide

/-! ## 第89条：法第46条与87号令第70条（乙） -/

/-- 默认：有正当理由放弃、合法改变都不担责；切到法第46条字面则担责。 -/
theorem d89_order70 :
    Deepen.Contract.liable46D true false true false true = [] ∧
    Deepen.Contract.liable46D true false true false false = [.supplier] ∧
    Deepen.Contract.liable46D true true false false false = [] ∧
    Deepen.Contract.liable46D true false true false true .gpl46 = [.supplier] := by decide

/-- 默认口径与 `Fulfil.bindingRisk` 一致：有人担责恰好当 bindingRisk 为真。 -/
theorem d89_agrees_bindingRisk (s c a u j : Bool) :
    (Deepen.Contract.liable46D s c a u j ≠ []) ↔ Fulfil.bindingRisk s (c && u) a j = true := by
  cases s <;> cases c <;> cases a <;> cases u <;> cases j <;> decide

/-! ## 第90条：重新评审的报告义务（乙） -/

theorem d90_always_report :
    Deepen.Contract.reportDue44D false = true ∧ Deepen.Contract.reportDue44D true = true ∧
    Deepen.Contract.reportDue44D false .mof64 = false := by decide

/-! ## 第91条：验收是否覆盖商务要求（乙） -/

/-- 默认：2号文施行（2026-02-01）后公告、验收的项目，只过条例第45条（技术1、服务2、安全3）而漏了
商务要求4的验收不合格；补上即合格；切到只看条例第45条则合格。施行前的项目只看条例第45条
（r7 第2节：上一版默认对2024年的验收也要求商务要求）。 -/
theorem d91_both_required :
    Deepen.Contract.acceptanceOKOn (some 20260301) (some 20261001) [1] [2] [3] [4] [1, 2, 3] =
      some false ∧
    Deepen.Contract.acceptanceOKOn (some 20260301) (some 20261001) [1] [2] [3] [4] [1, 2, 3, 4] =
      some true ∧
    Deepen.Contract.acceptanceOKOn (some 20260301) (some 20261001) [1] [2] [3] [4] [1, 2, 3]
      .gpr45Only = some true ∧
    Deepen.Contract.acceptanceOKOn (some 20240301) (some 20241001) [1] [2] [3] [4] [1, 2, 3] =
      some true ∧
    Deepen.Contract.acceptanceOKD [1] [2] [3] [4] [1, 2, 3] = false := by decide

/-! ## 第92条：有损公共利益时的单方变更（丙） -/

/-- 默认：继续履行有损公共利益时一方单方终止合法；无损时单方变更仍违法；切到另一读法仍待定。 -/
theorem d92_harmful_unilateral :
    Deepen.Contract.gpl50D true false .terminate = some true ∧
    Deepen.Contract.gpl50D false false .modify = some false ∧
    Deepen.Contract.gpl50D true false .terminate .undecided = none := by decide

/-- 默认口径下第92条问的情形（有损公共利益）不再有待定；唯一留待人工的是双方协商处理
无害合同（r3 第3节，`Deepen.Contract.agreed_harmless_open`，另列清单新条目）。 -/
theorem d92_decided (h a : Bool) (act : Deepen.Contract.Act)
    (hx : ¬ (h = false ∧ a = true ∧ act ≠ .keep)) :
    (Deepen.Contract.gpl50D h a act).isSome = true := by
  cases h <;> cases a <;> cases act <;> simp_all [Deepen.Contract.gpl50D, Deepen.Contract.gpl50]

end RuleGauge.Defaults.d4

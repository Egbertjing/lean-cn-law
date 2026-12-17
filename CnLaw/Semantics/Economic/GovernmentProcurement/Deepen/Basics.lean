-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Basics
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.General
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Methods
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Discrimination
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Oversight

/-! 深挖第二层：基础条款里"能算但还没写"的部分。

* 财政部令第101号《政府采购信息发布管理办法》第3、6、8、11、16、19、20条
  （原文 https://www.gov.cn/zhengce/2019-11/27/content_5717201.htm ，2026-12-13 取得）：
  信息种类与两类信息的责任分流、第6条括号里的计划单列市、第8条"同步发布"、
  第11条第1款"内容一致"的两两读法、第16条两款的后果差别、涉密项目与政府采购法第85条的衔接、
  第8/17条"省级"按财库〔2015〕135号含计划单列市、第20条"省级"两读。
* 政府采购法第2、6、7、12、17、18、25条，实施条例第3、5、7、15、26条：取得方式与标的三分、
  依法制定的目录、预算累计执行、目录制定机关、回避人员范围与申请资格、市场平均价格、
  自行采购的批准层级、行贿条款的主体对象、目录两类标准重叠、分级限额的补位、
  工程定义两部规范的宽窄、政策执行义务、需求征求意见的先后、价格总额事由接入谈判事由。

事实认定（真伪、"合理""必要""及时"等）一律是外部输入；条文用"等"留下的开放列举返回 none。 -/
namespace RuleGauge.Deepen.Basics

open RuleGauge.Publication (Owner Kind Medium Stamp Copies copies authoritative sameContent
  properChannel)
open RuleGauge.Formal.Basics (Tier Measure follows16)
open RuleGauge.Route (Scope Subject Catalogue Construction Regulator prescribedBy Grounds
  PriceCause totalPriceGround LocalLimits Level localLimit Interest Practice organized)

/-! ## 一、101号第3条：信息种类 -/

/-- 101号第3条列名的八种信息；`other` 承接两处"等"。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Info where
  | tenderNotice | prequalNotice | soleSourceNotice | resultNotice | contractNotice
  | complaintResult | inspectionResult | centerAssessment | other
  deriving DecidableEq, Repr

/-- 第3条：前五种为政府采购项目信息，后三种为政府采购监管信息；"等"字之外的种类 none。 -/
@[legal_model] def Info.category : Info → Option Kind
  | .tenderNotice | .prequalNotice | .soleSourceNotice | .resultNotice | .contractNotice =>
    some .project
  | .complaintResult | .inspectionResult | .centerAssessment => some .oversight
  | .other => none

/-- 列名的八种都有归类，只有列举外的种类需要外部认定。 -/
theorem info_named_classified (i : Info) : (i.category).isNone ↔ i = .other := by
  cases i <;> decide

/-- 第3条与第16条的衔接：某种信息漏发时的后果（`otherViolation` 为另有其他违反本办法行为）。
列举外的种类先要认定类别，返回 none。 -/
@[legal_model] def infoFollows (i : Info) (omitted otherViolation : Bool) : Option (List Measure) :=
  i.category.map fun k => follows16 k omitted otherViolation

/-- 第16条第1款（按条例第68条追究）只接项目信息：五种项目信息漏发必走这一条，
三种监管信息无论如何不会走到这一条。 -/
theorem info_route_by_category (i : Info) (o v : Bool) (ls : List Measure)
    (h : infoFollows i o v = some ls) :
    (.assess68 ∈ ls ↔ i.category = some .project ∧ o = true) := by
  cases i <;> cases o <;> cases v <;> simp [infoFollows, Info.category, follows16] at h ⊢ <;>
    subst h <;> decide

/-- 反向检验：漏发投诉处理结果、又无其他违规，不产生任何第16条后果；漏发中标结果公告即走第68条。 -/
theorem omitted_complaint_result :
    infoFollows .complaintResult true false = some [] ∧
    infoFollows .resultNotice true false = some [.assess68] ∧
    infoFollows .other true false = none := by decide

/-! ## 二、101号第6、8、20条：计划单列市 -/

/-- 中国政府采购网的一个省级分网。第6条括号："省级（自治区、直辖市、计划单列市）"，
计划单列市也有自己的分网。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Site where
  | prov (p : Nat) | plan (c : Nat)
  deriving DecidableEq, Repr

/-- 财政部门。`lower` 为设区的市、县、乡各级（第5条第2款"地方各级"）。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Dept where
  | ministry | prov (p : Nat) | plan (c : Nat) | lower (id : Nat)
  deriving DecidableEq, Repr

/-- 101号第6条第2句：省级（含计划单列市）财政部门监管本级省级分网。 -/
@[legal_model] def siteSupervisor : Site → Dept
  | .prov p => .prov p
  | .plan c => .plan c

/-- 地方预算单位所在地：所属省，及（若在计划单列市辖区内）该计划单列市。 -/
@[legal_model] structure Place where
  province : Nat
  planCity : Option Nat
  deriving DecidableEq, Repr

/-- 101号第8条第1款"所在行政区域的中国政府采购网省级分网"的候选分网。
计划单列市辖区同时在所属省的行政区域内，候选有两个。 -/
@[legal_model] def siteCandidates (x : Place) : List Site :=
  .prov x.province :: (x.planCity.map Site.plan).toList

/-- 只有一个候选时返回它；两个候选（计划单列市）原文不指明，返回 none 交解释。 -/
@[legal_model] def siteFor (x : Place) : Option Site :=
  match siteCandidates x with
  | [s] => some s
  | _ => none

/-- 第8条第1款的空档：分网归属只在计划单列市辖区内不确定。 -/
theorem plan_city_two_sites (x : Place) : siteFor x = none ↔ x.planCity.isSome := by
  cases h : x.planCity <;> simp [siteFor, siteCandidates, h]

/-- 第8条第1款"所在行政区域的省级分网"的读法：`planCity` 用计划单列市分网，`province` 用所属省分网，
`undecided` 保留原来的待定（`siteFor`）。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive SiteReading where
  | planCity | province | undecided
  deriving DecidableEq, Repr

-- 建议口径（律师清单第63条，待律师确认）：计划单列市辖区的预算单位用计划单列市分网（101号第6条括号把计划单列市列为省级，第5条第2款由本级财政部门监管，只有这样监管部门才对得上）；另一读法：`reading := .province` / `.undecided`
/-- 101号第8条第1款带默认口径的分网归属：不在计划单列市辖区的，结果同 `siteFor`。 -/
@[legal_model] def siteForD (x : Place) (reading : SiteReading := .planCity) : Option Site :=
  match x.planCity, reading with
  | none, _ => some (.prov x.province)
  | some c, .planCity => some (.plan c)
  | some _, .province => some (.prov x.province)
  | some _, .undecided => siteFor x

/-- 与 `Formal.Basics.platformTier` 一致：计划单列市分网的监管部门在计划单列市一级，
省、自治区、直辖市分网在省级。 -/
@[legal_model] def Site.isPlan : Site → Bool
  | .prov _ => false
  | .plan _ => true

theorem site_tier_agrees (s : Site) :
    Formal.Basics.platformTier .provincial s.isPlan =
      some (match siteSupervisor s with | .plan _ => .planCity | _ => .province) := by
  cases s <;> rfl

/-- 第5条与第6、8条衔接：计划单列市本级预算单位的发布活动由计划单列市财政部门监管（第5条第2款），
只有用计划单列市分网，平台监管部门才和它一致；用所属省的分网，两者分离。 -/
theorem plan_unit_alignment (p c : Nat) (s : Site) (hs : s ∈ siteCandidates ⟨p, some c⟩) :
    siteSupervisor s = .plan c ↔ s = .plan c := by
  simp [siteCandidates] at hs
  rcases hs with rfl | rfl <;> simp [siteSupervisor]

/-- 第8条第2款、第17条、第20条的主体层级。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Body where
  | ministry | province | planCity | prefecture | county | township
  deriving DecidableEq, Repr

@[legal_model] def Body.tier : Body → Option Tier
  | .ministry => some .central
  | .province => some .province
  | .planCity => some .planCity
  | .prefecture => some .prefecture
  | .county => some .county
  | .township => some .township

/-- 第8条第2款、第17条"省级以上"：按财库〔2015〕135号二（三）"省级（含计划单列市，下同）财政部门指定的
媒体"，含计划单列市。（修正：旧版两读，135号已写明，收成一种。） -/
@[legal_model] def provincialOrUp : Body → Bool
  | .ministry | .province | .planCity => true
  | _ => false

/-- 第20条（只"省级"，不含财政部）两读：135号只说信息公开渠道，没说制定实施办法。 -/
@[legal_model] def mayIssueRules2 (wide : Bool) (b : Body) : Bool :=
  b == .province || (wide && b == .planCity)

/-- 每个主体（含计划单列市）都与 `Formal.Basics.designatorOK`、`mayIssueRules` 一致（第20条同一读法下）。 -/
theorem readings_agree_off_plan (w : Bool) (b : Body) (t : Tier) (h : b.tier = some t) :
    provincialOrUp b = Formal.Basics.designatorOK t ∧
    mayIssueRules2 w b = Formal.Basics.mayIssueRules w t := by
  cases b <;> simp [Body.tier] at h <;> subst h <;> cases w <;> decide

/-- 计划单列市：指定媒体一种结论（可以），制定实施办法仍随读法。 -/
theorem readings_split_plan :
    provincialOrUp .planCity = true ∧ provincialOrUp .prefecture = false ∧
    mayIssueRules2 true .planCity = true ∧ mayIssueRules2 false .planCity = false := by decide

/-! ## 三、101号第8条第2款、第11条：同步与一致 -/

/-- 第8条第2款"同步发布"：其他指定媒体的每份副本与第11条第2款的准据副本同日。
没有准据副本（总网、省级分网都没发）时返回 none。 -/
@[legal_model] def synced (x : Copies) : Option Bool :=
  (authoritative x).map fun s => x.other.all fun q => q.day == s.day

theorem authoritative_none_iff (x : Copies) :
    authoritative x = none ↔ x.national = none ∧ x.regional = none := by
  cases hn : x.national <;> cases hr : x.regional <;> simp [authoritative, hn, hr]

/-- 只在其他媒体发布：第11条第2款无准据，且无论中央地方都已违反第8条第1款。 -/
theorem other_media_only (o : Owner) (xs : List Stamp) :
    authoritative ⟨none, none, xs⟩ = none ∧ properChannel o ⟨none, none, xs⟩ = false ∧
    synced ⟨none, none, xs⟩ = none := by
  cases o <;> simp [authoritative, properChannel, synced]

theorem authoritative_mem (x : Copies) (s : Stamp) (h : authoritative x = some s) :
    s ∈ copies x := by
  cases en : x.national <;> simp [authoritative, en] at h
  · simp [copies, en, h]
  · simp [copies, en, h]

/-- 第11条第1款"不同媒体发布的同一信息内容一致"是两两一致；已有 `sameContent` 只与准据副本比较，
二者等价。 -/
theorem sameContent_pairwise (x : Copies) (s : Stamp) (h : authoritative x = some s) :
    sameContent x = some true ↔ ∀ p ∈ copies x, ∀ q ∈ copies x, p.payload = q.payload := by
  have m := authoritative_mem x s h
  simp only [sameContent, h, Option.some.injEq, List.all_eq_true, beq_iff_eq]
  constructor
  · intro all p hp q hq
    rw [all p hp, all q hq]
  · intro pw q hq
    exact pw q hq s m

/-- 第8条第2款与第11条的分工：同文不同日的副本不违反第11条第1款，却不是"同步"发布；
期限仍按第11条第2款以省级分网日期为准（`Publication.lookup` 给出 divergent）。 -/
theorem same_text_not_synced :
    sameContent Publication.staggered = some true ∧
    synced Publication.staggered = some false ∧
    (authoritative Publication.staggered).map Stamp.day = some 1 := by decide

/-- 第11条第1款与第16条第2款：发布主体在不同媒体发布的内容不一致，属"其他违反本办法规定行为"，
走责令改正、警告；与漏发（第1款）可并存。 -/
@[legal_model] def art11Follows (k : Kind) (omitted : Bool) (x : Copies) : List Measure :=
  follows16 k omitted (sameContent x == some false)

theorem inconsistent_warned (k : Kind) (o : Bool) (x : Copies) (h : sameContent x = some false) :
    .warning ∈ art11Follows k o x ∧ .correct ∈ art11Follows k o x := by
  cases k <;> cases o <;> simp [art11Follows, follows16, h]

/-! ## 四、101号第16条两款的后果差别 -/

/-- 第16条第1款转条例第68条第(二)项"未依法在指定的媒体上发布政府采购项目信息"，再转政府采购法
第71、78条；采用 `Contest.officeEffect` 的 `.noInfo`。 -/
@[legal_model] def omissionEffect (agent : Bool) : Option Contest.OfficeEffect :=
  Contest.officeEffect (if agent then .agent else .buyer) .noInfo 0 false false

/-- 两款后果不同：漏发项目信息（第1款）可以并处罚款；其他违反本办法行为（第2款）只有
改正、警告、处理建议、通报，没有罚款。采购人和代理机构在第1款下后果相同。 -/
theorem omission_may_fine (a : Bool) :
    omissionEffect a = some ⟨true, true, true, false, .optionalCap 100000, false⟩ ∧
    follows16 .oversight false true = [.correct, .warning, .recommendHandling, .circulate] := by
  cases a <;> decide

/-! ## 五、101号第19条与政府采购法第85条 -/

/-- 衔接一致：涉密项目在政府采购法下整体不适用（第85条，`Scope.covered` 为 false），在101号令下
转国家有关规定（第19条），两条都不让它进入一般发布规则。 -/
theorem classified_both_exclude (s : Scope) (h : s.nationalSecurityOrSecret = true) (ymd : Nat)
    (hy : Formal.Basics.order101Start ≤ ymd) :
    s.covered = false ∧ Formal.Basics.regime ymd true = .classifiedRules := by
  refine ⟨Route.secret_outside s h, ?_⟩
  simp [Formal.Basics.regime, Formal.Basics.order101Start] at hy ⊢
  omega

/-! ## 六、政府采购法第2条：取得方式、标的、依法制定的目录 -/

/-- GPL 2 第4款列名的取得方式；`other` 承接"等"。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Mode where
  | buy | lease | entrust | hire | other
  deriving DecidableEq, Repr

/-- GPL 2 第4款"以合同方式有偿取得"：不是合同或无偿即不是采购；列名方式即是；
列举外方式交外部认定。 -/
@[legal_model] def acquisition (byContract paid : Bool) (m : Mode) : Option Bool :=
  if !byContract || !paid then some false else if m == .other then none else some true

theorem acquisition_iff (c p : Bool) (m : Mode) :
    acquisition c p m = some true ↔ c = true ∧ p = true ∧ m ≠ .other := by
  cases c <;> cases p <;> cases m <;> decide

theorem gratuitous_never (c : Bool) (m : Mode) : acquisition c false m = some false := by
  cases c <;> cases m <;> rfl

/-- GPL 2 第5–7款：货物为物品，工程为建设工程，服务为二者以外。既是物品又属建设工程时本条
不定归属（实施条例第7条另作分流），返回 none。 -/
@[legal_model] def classifySubject (thing construction : Bool) : Option Subject :=
  match thing, construction with
  | true, true => none
  | true, false => some .goods
  | false, true => some .works
  | false, false => some .services

/-- 服务是兜底类：凡不是物品也不是建设工程的，都是服务；三类互斥。 -/
theorem services_residual (t c : Bool) :
    classifySubject t c = some .services ↔ t = false ∧ c = false := by
  cases t <;> cases c <;> decide

theorem subject_exclusive (t c : Bool) (a b : Subject)
    (ha : classifySubject t c = some a) (hb : classifySubject t c = some b) : a = b := by
  rw [ha] at hb
  exact Option.some.inj hb

/-- 工程定义里列名的行为。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive WorksAct where
  | newBuild | rebuild | expand | decorate | demolish | repair | other
  deriving DecidableEq, Repr

/-- GPL 2 第6款：新建、改建、扩建、装修、拆除、修缮"等"——列名六种都是工程。 -/
@[legal_model] def gplWorks : WorksAct → Option Bool
  | .other => none
  | _ => some true

/-- GPR 7 第2款："**前款所称**工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、
拆除、修缮等"。这个定义只用于第1款——政府采购工程"采用招标方式采购的，适用《中华人民共和国招标投标法》
及其实施条例"——决定招标时是否转招标投标法（措辞与招标投标法实施条例第2条相同）。装修、拆除、修缮须与
新建、改建、扩建相关（`related`，外部事实）才属"前款所称工程"。返回 false 只表示不进第1款的招标投标法分流，
**不表示不是工程**：是否政府采购工程看法第2条（`gplWorks`）。 -/
@[legal_model] def gprWorks (related : Bool) : WorksAct → Option Bool
  | .newBuild | .rebuild | .expand => some true
  | .decorate | .demolish | .repair => some related
  | .other => none

/-- 条例第7条第1款招标转招标投标法的工程，都是法第2条的工程（包含关系）。 -/
theorem gpr_works_narrower (r : Bool) (a : WorksAct) (h : gprWorks r a = some true) :
    gplWorks a = some true := by
  cases a <;> cases r <;> simp_all [gprWorks, gplWorks]

/-- 两个定义管两件事，不冲突：与新建、改建、扩建无关的单独修缮、装修、拆除，按法第2条是政府采购工程；
它不是条例第7条第2款"前款所称工程"，所以招标时不转招标投标法（按政府采购法招标）。
（修正：旧名 `standalone_repair_diverges`，旧注释说"条例第7条不算工程"，把第7条第2款的"前款所称"漏掉了；
律师清单第64条撤回。） -/
theorem standalone_repair_not_bidding_law_works (a : WorksAct)
    (h : a = .decorate ∨ a = .demolish ∨ a = .repair) :
    gplWorks a = some true ∧ gprWorks false a = some false := by
  rcases h with rfl | rfl | rfl <;> decide

/-- 问"是不是工程"时问的是哪件事：`gplScope` = 是否政府采购法第2条的工程（定采购对象类别）；
`bidLawRouting` = 招标时是否属条例第7条第1款转招标投标法的工程。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive WorksPurpose where
  | gplScope | bidLawRouting
  deriving DecidableEq, Repr

/-- 按用途判"工程"。`related` 只在 `bidLawRouting` 下起作用。（替代旧 `worksD`：旧版把条例第7条当作
"是否工程"的另一读法，切过去会把单独修缮判成"不是工程"，结论错误。） -/
@[legal_model] def worksFor (purpose : WorksPurpose) (related : Bool) (a : WorksAct) : Option Bool :=
  match purpose with
  | .gplScope => gplWorks a
  | .bidLawRouting => gprWorks related a

/-- 反向检验（复核 r1 第4节、r7 第9节）：单独修缮是政府采购工程（旧 `worksD … .gpr` 判 `some false`，错）；
它招标时不转招标投标法。与新建相关的修缮两样都是。 -/
theorem standalone_repair_purposes :
    worksFor .gplScope false .repair = some true ∧
    worksFor .bidLawRouting false .repair = some false ∧
    worksFor .bidLawRouting true .repair = some true := by decide

/-- 用于第1款分流时判"是"的，用于定类别也一定判"是"（全称量化）。 -/
theorem routing_implies_scope (r : Bool) (a : WorksAct)
    (h : worksFor .bidLawRouting r a = some true) : worksFor .gplScope r a = some true :=
  gpr_works_narrower r a h

/-- GPL 2 第2、3款"依法制定的集中采购目录"：制定机关不合 GPL 7 权限的目录不算目录，
项目按目录外处理，适用与否只看限额。 -/
@[legal_model] def lawfulCatalogue (central : Bool) (r : Regulator) (c : Catalogue) : Catalogue :=
  if prescribedBy central false r then c else .outside

theorem unlawful_catalogue_needs_limit (s : Scope) (central : Bool) (r : Regulator)
    (h : prescribedBy central false r = false)
    (ok : ({s with catalogue := lawfulCatalogue central r s.catalogue} : Scope).covered = true) :
    s.limit ≤ s.funding.amount := by
  have := ((Route.coverage_iff _).mp ok).2.2.2.2.1
  simpa [lawfulCatalogue, h] using this

/-- 反向检验：地方项目的目录由省级政府以外的机关（`other`）制定，目录内项目不因此适用本法。 -/
theorem rogue_catalogue_example :
    lawfulCatalogue false .other .general = .outside ∧
    lawfulCatalogue false .provinceAgent .general = .general ∧
    lawfulCatalogue true .province .general = .outside := by decide

/-! ## 七、政府采购法第6条：按批准的预算累计执行 -/

/-- 预算版本按时间先后（金额，是否经批准）；适用最后一个经批准的版本。 -/
@[legal_model] def currentBudget (versions : List (Nat × Bool)) : Option Nat :=
  ((versions.filter (·.2)).getLast?).map (·.1)

/-- GPL 6：同一预算项目下全部采购的累计金额不超过现行批准预算；无批准预算返回 none。 -/
@[legal_model] def withinBudget (versions : List (Nat × Bool)) (spent : List Nat) : Option Bool :=
  (currentBudget versions).map (spent.sum ≤ ·)

/-- 未经批准的调增不改变上限。 -/
theorem unapproved_raise_ignored (vs : List (Nat × Bool)) (b : Nat) :
    currentBudget (vs ++ [(b, false)]) = currentBudget vs := by
  simp [currentBudget, List.filter_append]

theorem approved_adjustment_applies (vs : List (Nat × Bool)) (b : Nat) :
    currentBudget (vs ++ [(b, true)]) = some b := by
  simp [currentBudget, List.filter_append]

/-- 与单笔判定 `approvedBudget` 一致。 -/
theorem single_purchase_agrees (a p : Nat) :
    withinBudget [(a, true)] [p] = some (Route.approvedBudget a p true) := by
  simp [withinBudget, currentBudget, Route.approvedBudget]
  rfl

/-- 反向检验：每笔都不超预算（单笔判定通过），累计超过即违反第6条。 -/
theorem per_item_insufficient :
    Route.approvedBudget 100 60 true = true ∧ withinBudget [(100, true)] [60, 60] = some false := by
  decide

/-- 多花不会让已超支变回合规。 -/
theorem overspend_persists (vs : List (Nat × Bool)) (xs : List Nat) (y : Nat)
    (h : withinBudget vs xs = some false) : withinBudget vs (y :: xs) = some false := by
  cases e : currentBudget vs <;> simp_all [withinBudget]
  grind

/-! ## 八、政府采购法第7条、条例第3、5条：目录的制定机关、两类标准、分级限额 -/

/-- GPL 7：中央预算项目的目录只能由国务院确定。 -/
theorem central_council_only (t : Bool) (r : Regulator) :
    prescribedBy true t r = true ↔ r = .council := by
  cases t <;> cases r <;> decide

/-- GPL 7"确定并公布"：制定机关合格且已公布的目录才确定集中采购范围。 -/
@[legal_model] def catalogueInForce (central : Bool) (r : Regulator) (published : Bool) : Bool :=
  prescribedBy central false r && published

theorem catalogue_needs_both (c : Bool) (r : Regulator) (p : Bool) :
    catalogueInForce c r p = true ↔ prescribedBy c false r = true ∧ p = true := by
  simp [catalogueInForce]

/-- GPR 3 两类列入标准同时满足时，条文不指明列入哪一类，返回 none；都不满足为目录外。 -/
@[legal_model] def basisCategory (uniform common systemSpecial pooled : Bool) : Option Catalogue :=
  match uniform && common, systemSpecial && pooled with
  | true, true => none
  | true, false => some .general
  | false, true => some .departmental
  | false, false => some .outside

/-- 与已有 `catalogueBasis` 一致：给出的类别其标准一定满足，且另一类标准不满足。 -/
theorem basisCategory_sound (u c sp pl : Bool) (k : Catalogue)
    (h : basisCategory u c sp pl = some k) (hk : k ≠ .outside) :
    Route.catalogueBasis u c sp pl k = true ∧
      Route.catalogueBasis u c sp pl (if k = .general then .departmental else .general) = false := by
  cases u <;> cases c <;> cases sp <;> cases pl <;> cases k <;>
    simp_all [basisCategory, Route.catalogueBasis]

/-- 空档：两类标准都满足的项目，GPR 3 不排先后。 -/
theorem basis_overlap : basisCategory true true true true = none := rfl

/-- GPR 5："可以"分级确定限额。省级只定一个统一限额时它适用于各级；分级确定的优先。 -/
@[legal_model] def levelLimit (unified : Option Nat) (p : LocalLimits) (l : Level) : Option Nat :=
  match localLimit p l with
  | some n => some n
  | none => unified

theorem differentiated_wins (u : Option Nat) (p : LocalLimits) (l : Level) (n : Nat)
    (h : localLimit p l = some n) : levelLimit u p l = some n := by
  simp [levelLimit, h]

theorem unified_fills (n : Nat) (l : Level) : levelLimit (some n) ⟨none, none, none⟩ l = some n := by
  cases l <;> rfl

/-- 既无统一也无分级限额时没有可用数额（与 `no_local_default` 一致）。 -/
theorem no_limit_none (l : Level) : levelLimit none ⟨none, none, none⟩ l = none := by
  cases l <;> rfl

/-! ## 九、条例第7条款末、第8条：政策执行与两层媒体 -/

/-- GPR 7 款末：工程及与工程建设有关的货物、服务，不论走招标投标法还是政府采购法，都执行政府采购政策。 -/
@[legal_model] def policyApplies (s : Scope) (k : Construction) (tender : Bool) : Bool :=
  Route.regime s k tender != .outside

theorem policy_both_routes (s : Scope) (k : Construction) (t : Bool) :
    policyApplies s k t = s.covered := by
  cases hs : s.covered <;> cases hk : k.linked <;> cases t <;>
    simp [policyApplies, Route.regime, hs, hk]

/-- GPR 8 与 101号第8条叠加（地方预算单位，非商业秘密）：两条同时要求。`subsiteNational`
= 省级分网是否算"国务院财政部门指定的媒体"。财库〔2015〕135号二（三）：财政部指定的媒体"包括中国政府
采购网"，地方分网是"省级财政部门"指定的本地区媒体，500万元以上由分网"推送至中央主网发布"——
分网不是国务院财政部门指定的媒体，忠于原文的取值是 false；true 只作对照保留。 -/
@[legal_model] def localPublished (subsiteNational : Bool) (x : Copies) (budget threshold : Nat) : Bool :=
  properChannel .local x &&
    Route.published budget threshold false true x.regional.isSome
      (x.national.isSome || (subsiteNational && x.regional.isSome))

/-- 地方大额项目须总网、省级分网都有（总网一份按135号由分网推送，义务主体见
`Extern.Route.local_buyer_done_subsite_owes`）。 -/
theorem local_large_needs_both (x : Copies) (b t : Nat) (h : t ≤ b) :
    localPublished false x b t = true ↔ x.regional.isSome = true ∧ x.national.isSome = true := by
  cases hn : x.national <;> cases hr : x.regional <;>
    simp [localPublished, properChannel, Route.published, Route.mediumDue, h, hn, hr]

/-- 只在总网发布：GPR 8 两款都满足，101号第8条要求地方单位在所在地分网发布，未满足。两条可以同时满足
（两处都发），这是101号在条例之上加了渠道要求，不是冲突。对照：分网算国务院财政部门指定媒体的读法下
只发分网即够——这个读法与135号不符。 -/
theorem national_only_local_fails (n : Stamp) (b t : Nat) (h : t ≤ b) :
    Route.published b t false true false true = true ∧
    localPublished false ⟨some n, none, []⟩ b t = false ∧
    localPublished true ⟨none, some n, []⟩ b t = true := by
  simp [localPublished, properChannel, Route.published, Route.mediumDue, h]

-- 口径（律师清单第65条，复核 r1 第3节后改）：省级分网不算"国务院财政部门指定的媒体"（135号二（三）），
-- 地方大额项目条例第8条第2款要等分网推送到总网后才满足；推送是分网的义务（第113条），采购人只在分网发布即已
-- 尽了自己的义务。另一读法：`subsiteNational := true`（与135号不符，只作对照）。
/-- GPR 8 与 101号第8条叠加的默认口径版本：参数顺序同 `localPublished`，读法放最后。
（修正：旧默认 `true`，与第113条 `local_buyer_done_subsite_owes` 对同一份公告结论相反。） -/
@[legal_model] def localPublishedD (x : Copies) (budget threshold : Nat) (subsiteNational : Bool := false) :
    Bool :=
  localPublished subsiteNational x budget threshold

/-- 反向检验（复核 r1 第3节反例）：地方项目预算600万元只在省级分网发布。旧默认判已合规；现在判条例第8条
第2款尚未满足（与第113条一致），分网推送到总网后满足。 -/
theorem subsite_only_awaits_push (s : Stamp) :
    localPublishedD ⟨none, some s, []⟩ 6000000 5000000 = false ∧
    localPublishedD ⟨none, some s, []⟩ 6000000 5000000 true = true ∧
    localPublishedD ⟨some s, some s, []⟩ 6000000 5000000 = true := by
  simp [localPublishedD, localPublished, properChannel, Route.published, Route.mediumDue]

/-! ## 十、政府采购法第12条：回避人员与申请资格 -/

/-- GPL 12 第2款列名的相关人员与采购人员；"等"之外的人员（如竞争性磋商小组）交外部认定。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Staff where
  | procurementStaff | tenderPanel | negotiationPanel | inquiryPanel | other
  deriving DecidableEq, Repr

/-- GPL 12 第1款：有利害关系的必须回避。列名人员直接判；列举外人员有利害关系时 none。 -/
@[legal_model] def mustRecuse (who : Staff) (i : Interest) : Option Bool :=
  if !i.recuse then some false else if who == .other then none else some true

theorem named_staff_recuse (who : Staff) (i : Interest) (h : who ≠ .other) :
    mustRecuse who i = some i.recuse := by
  cases hr : i.recuse <;> cases who <;> simp_all [mustRecuse]

/-- GPL 12 第1款第2句：申请回避的理由是与"其他供应商"的利害关系，申请人不能以与自己的关系申请。 -/
@[legal_model] def mayRequestRecusal (applicant interestedSupplier : Nat) : Bool := applicant != interestedSupplier

theorem own_interest_no_request (a : Nat) : mayRequestRecusal a a = false := by
  simp [mayRequestRecusal]

/-! ## 十一、条例第26条：价格总额事由接入谈判事由 -/

/-- GPL 30 四项事由，第(四)项按 GPR 26 第二句（`totalPriceGround`）三值判定：其余事由成立即成立；
否则看价格总额：列举原因成立，列举外原因待人工（none），能算出总价不成立。 -/
@[legal_model] def negotiationFinding (g : Grounds) (cannotCompute : Bool) (cause : PriceCause) : Option Bool :=
  if ({g with totalIndeterminate := false} : Grounds).negotiation then some true
  else match totalPriceGround cannotCompute cause with
    | .established => some true
    | .review => none
    | .notEstablished => some false

/-- 把第(四)项的结论写回 `totalIndeterminate`。 -/
@[legal_model] def withTotal (g : Grounds) (x : Bool) : Grounds := {g with totalIndeterminate := x}

theorem withTotal_negotiation (g : Grounds) (x : Bool) :
    (withTotal g x).negotiation = ((withTotal g false).negotiation || x) := by
  cases x <;> simp [withTotal, Route.Grounds.negotiation]

/-- 判定给出结论时，与把结论写回 `totalIndeterminate` 后的已有 `Grounds.negotiation` 一致。 -/
theorem negotiationFinding_agrees (g : Grounds) (c : Bool) (p : PriceCause) (b : Bool)
    (h : negotiationFinding g c p = some b) :
    b = (withTotal g (decide (totalPriceGround c p = .established))).negotiation := by
  rw [withTotal_negotiation]
  unfold negotiationFinding at h
  have e : ({g with totalIndeterminate := false} : Grounds) = withTotal g false := rfl
  rw [e] at h
  cases hb : (withTotal g false).negotiation
  · simp only [hb, Bool.false_eq_true, ite_false] at h
    cases ht : totalPriceGround c p <;> simp_all
  · simp only [hb, ite_true, Option.some.injEq] at h
    simp [h]

/-- 反向检验：其余事由都不成立时，列举外原因只到"待人工"，能算出总价判不成立，专利原因成立。 -/
theorem price_cause_example (g : Grounds) (h : ({g with totalIndeterminate := false} : Grounds).negotiation = false) :
    negotiationFinding g true .other = none ∧ negotiationFinding g false .patent = some false ∧
    negotiationFinding g true .patent = some true := by
  simp [negotiationFinding, h, totalPriceGround]

/-! ## 十二、政府采购法第17、18、25条，条例第15条 -/

/-- GPL 17"采购价格低于市场平均价格"：以外部给出的市场价格样本算平均，用乘法比较避免除法取整。
无样本返回 none。 -/
@[legal_model] def belowMarketAverage (price : Nat) (market : List Nat) : Option Bool :=
  if market.isEmpty then none else some (decide (price * market.length < market.sum))

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem mul_length_le (p : Nat) (xs : List Nat) (h : ∀ x ∈ xs, p ≤ x) : p * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x m => h x (List.mem_cons_of_mem a m))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- 低于每一个样本价格，必低于平均价格。 -/
theorem below_every_below_average (p : Nat) (xs : List Nat) (ne : xs ≠ [])
    (h : ∀ x ∈ xs, p < x) : belowMarketAverage p xs = some true := by
  cases xs with
  | nil => exact absurd rfl ne
  | cons a t =>
    have ha := h a (by simp)
    have ht := mul_length_le p t (fun x m => Nat.le_of_lt (h x (List.mem_cons_of_mem a m)))
    simp only [belowMarketAverage, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      List.length_cons, List.sum_cons, Nat.mul_succ, Option.some.injEq]
    apply decide_eq_true
    omega

/-- 样本全为同一价格时，等于该价格不算低于平均（与 `no_market_equality` 一致）。 -/
theorem flat_market (p n : Nat) (hn : 0 < n) :
    belowMarketAverage p (List.replicate n p) = some false := by
  cases n with
  | zero => omega
  | succ k =>
    have hs : ∀ m : Nat, (List.replicate m p).sum = m * p := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
    simp [belowMarketAverage, hs, Nat.mul_comm]

/-- GPL 18 末句：单位自行采购目录内项目须经"省级以上人民政府"批准；`approver` 为作出批准的
人民政府层级，未批准为 none。 -/
@[legal_model] def selfApprovalOK (approver : Option Tier) : Bool := approver.any (·.rank ≤ 1)

theorem self_approval_tier (cat : Catalogue) (hc : cat ≠ .outside) (u : Bool) (t : Option Tier)
    (h : organized cat u (selfApprovalOK t) .self = true) :
    ∃ x, t = some x ∧ x.rank ≤ 1 := by
  have := ((Route.in_catalogue_self_iff hc u _).mp h).2
  cases t with
  | none => simp [selfApprovalOK] at this
  | some x => exact ⟨x, rfl, by simpa [selfApprovalOK] using this⟩

/-- 反向检验：设区的市人民政府的批准不能让目录内项目自行采购。 -/
theorem prefecture_approval_insufficient :
    organized .general true (selfApprovalOK (some .prefecture)) .self = false ∧
    organized .general true (selfApprovalOK (some .province)) .self = true := by decide

/-- GPL 25 第2、3句的主体与对象：供应商向五类列名人员行贿；代理机构向采购人行贿。
其余组合只能经第1句或"其他不正当手段"兜底，交外部定性（none）。 -/
@[legal_model] def briberyCovered (giver : Party.Role) (target : Party.Target) : Option Bool :=
  match giver with
  | .supplier => if target.named then some true else none
  | .agency => if target == .buyer then some true else none
  | _ => none

/-- 字面空档：代理机构向评标委员会成员行贿，不在第3句列名对象内。 -/
theorem agency_panel_gap :
    briberyCovered .agency .tenderPanel = none ∧ briberyCovered .agency .buyer = some true ∧
    briberyCovered .supplier .agency = some true ∧
    briberyCovered .supplier .consultationPanel = none := by decide

/-- 第25条第2、3句的读法：`catchAll` 让列名外对象经"其他不正当手段"兜底，`namedOnly` 保留原来的待定。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive BriberyReading where
  | catchAll | namedOnly
  deriving DecidableEq, Repr

-- 建议口径（律师清单第66条，待律师确认）：代理机构（及供应商）向列名以外的人行贿，直接落入第25条第3句（第2句）"其他不正当手段"（文义：行贿本身就是不正当手段）；另一读法：`reading := .namedOnly`
/-- 带默认口径的第25条覆盖判断：供应商、代理机构以外的主体不在第2、3句内，仍 none。 -/
@[legal_model] def briberyCoveredD (giver : Party.Role) (target : Party.Target)
    (reading : BriberyReading := .catchAll) : Option Bool :=
  match reading, giver with
  | .catchAll, .supplier | .catchAll, .agency => some true
  | _, _ => briberyCovered giver target

/-- 与已有 `supplierImproper` 一致：供应商行贿列名对象，第2句直接成立。 -/
theorem supplier_bribery_agrees (t : Party.Target) (o : Bool) (h : briberyCovered .supplier t = some true) :
    Party.supplierImproper [t] o = true := by
  cases t <;> simp_all [briberyCovered, Party.Target.named, Party.supplierImproper]

/-- 律师清单第14条：供应商向未列名对象（竞争性磋商小组成员等）行贿能否行政处罚。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive BriberyPenaltyReading where
  /-- 处罚无明文不罚：GPL-077(四) 只列采购人、采购代理机构，GPR-072(一) 只列评标委员会、
      竞争性谈判小组、询价小组。 -/
  | listedOnly
  /-- 交人工核（原 `briberyCovered` 的 none）。 -/
  | pending
  deriving DecidableEq, Repr

-- 建议口径（律师清单第14条，待律师确认）：供应商向磋商小组里的评审专家行贿，没有行政处罚的明文依据，不依 GPL-077 第一款处罚；向小组里的采购人代表（或采购人其他人员）行贿，属 GPL-077(四)"向采购人……行贿"，照罚（复核 r7 第10节后补）；另一读法：`reading := .pending`
/-- 供应商行贿能否依 GPL-077 第一款（经 GPR-072 第1款第(一)项）行政处罚。`buyerRep` = 受贿人是采购人
派出的人员（如磋商小组中的采购人代表，财库〔2014〕214号第14条"磋商小组由采购人代表和评审专家共3人以上
单数组成"），外部认定；向他行贿即向采购人行贿，落入 GPL-077 第1款第(四)项，与对象所在小组是否列名无关。 -/
@[legal_model] def supplierBriberyPunishable (target : Party.Target)
    (reading : BriberyPenaltyReading := .listedOnly) (buyerRep : Bool := false) : Option Bool :=
  if target.named || buyerRep then some true
  else match reading with
    | .listedOnly => some false
    | .pending => none

/-- 采购人代表恒可罚（全称量化，任何对象、任何读法）。 -/
theorem buyer_rep_punishable (t : Party.Target) (r : BriberyPenaltyReading) :
    supplierBriberyPunishable t r true = some true := by
  simp [supplierBriberyPunishable]

/-- 反向检验（复核 r7 第10节）：向磋商小组中的采购人代表行贿——旧版不分代表、专家，一律判不罚；
现在判可罚。向小组中的评审专家行贿仍按默认不罚。 -/
theorem consultation_buyer_rep :
    supplierBriberyPunishable .consultationPanel .listedOnly true = some true ∧
    supplierBriberyPunishable .consultationPanel = some false := by decide

/-- GPR 15 第3句："就确定采购需求"征求社会公众意见，须在需求确定之前（同日视为之前）。
非公共服务项目不要求。 -/
@[legal_model] def consultedInTime (publicService : Bool) (consulted : Option Nat) (fixed : Nat) : Bool :=
  !publicService || consulted.any (· ≤ fixed)

@[legal_model] def demandPreparedTimed (d : Route.Demand) (complete clear : Bool) (consulted : Option Nat)
    (fixed : Nat) : Bool :=
  d.prepared complete clear (consultedInTime d.publicService consulted fixed)

/-- 反向检验：公共服务项目在需求确定之后才征求意见，与没征求一样不合格。 -/
theorem late_consultation_fails (d : Route.Demand) (h : d.publicService = true) (a b : Bool)
    (c fixed : Nat) (late : fixed < c) : demandPreparedTimed d a b (some c) fixed = false := by
  have : consultedInTime true (some c) fixed = false := by
    simp [consultedInTime]; omega
  simp [demandPreparedTimed, h, this, Route.Demand.prepared]

end RuleGauge.Deepen.Basics

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.Basics

@[legal_model] def ruleMOF101003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 3, "条文"⟩,
      "本办法所称政府采购信息，是指依照政府采购有关法律制度规定应予公开的公开招标公告、资格预审公告、单一来源采购公示、中标（成交）结果公告、政府采购合同公告等政府采购项目信息，以及投诉处理结果、监督检查处理结果、集中采购机构考核结果等政府采购监管信息。"⟩
    methods := [.literal, .systematic]
    conclusion := "区分项目信息与监管信息"
    scopeNote := "仅剩判断：信息是否“依照政府采购有关法律制度规定应予公开”（由其他规定确定，外部输入）、列举外种类属项目信息还是监管信息（“等”，Info.category返回none）" }
  (
    @RuleGauge.Deepen.Basics.Info.category,
    @RuleGauge.Deepen.Basics.infoFollows)

@[legal_model] def ruleMOF101006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 6, "条文"⟩,
      "财政部对中国政府采购网进行监督管理。省级（自治区、直辖市、计划单列市）财政部门对中国政府采购网省级分网进行监督管理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政部监管总网、省级（自治区、直辖市、计划单列市）财政部门监管本级省级分网"
    scopeNote := "仅剩判断：无；计划单列市一级在Tier中，本市分网由计划单列市财政部门监管（platformTier的planSite、siteSupervisor）；第8条分网归属见MOF101-008" }
  (
    @RuleGauge.Deepen.Basics.siteSupervisor,
    @RuleGauge.Deepen.Basics.Site.isPlan)

@[legal_model] def ruleMOF101008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 8, "条文"⟩,
      "中央预算单位政府采购信息应当在中国政府采购网发布，地方预算单位政府采购信息应当在所在行政区域的中国政府采购网省级分网发布。除中国政府采购网及其省级分网以外，政府采购信息可以在省级以上财政部门指定的其他媒体同步发布。"⟩
    methods := [.literal, .systematic]
    conclusion := "地方本省分网与中央总网必发"
    scopeNote := "仅剩判断：其他媒体是否确经省级以上财政部门指定（事实认定）、计划单列市辖区内预算单位“所在行政区域”的分网指所属省还是计划单列市（两候选，siteFor返回none；plan_unit_alignment显示取计划单列市分网才与第5条监管部门一致）；“省级以上”含计划单列市已按财库〔2015〕135号二（三）“省级（含计划单列市，下同）财政部门指定的媒体”收成一种（designatorOK/provincialOrUp），原文 https://www.gov.cn/gongbao/content/2015/content_2975896.htm"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 17, "条文"⟩,
      "指定媒体违反本办法规定的，由实施指定行为的省级以上财政部门依法责令限期改正，对直接负责的主管人员和其他直接责任人员，建议其行政主管部门或者有关机关依法依规处理，并予通报。"⟩, .relatedProvision, "媒体违规的处理机关（实施指定的省级以上财政部门）与后果清单"⟩] }
  (
    @RuleGauge.Deepen.Basics.siteCandidates,
    @RuleGauge.Deepen.Basics.siteFor,
    @RuleGauge.Deepen.Basics.siteForD,
    @RuleGauge.Deepen.Basics.provincialOrUp,
    @RuleGauge.Deepen.Basics.synced)

@[legal_model] def ruleMOF101020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 20, "条文"⟩,
      "省级财政部门可以根据本办法制定具体实施办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "仅省级财政部门可制定实施办法，窄于第8条指定权"
    scopeNote := "仅剩判断：第20条“省级”是否含计划单列市（135号的“含计划单列市”说的是信息公开渠道、没说制定实施办法，第6条括号只写在第6条，两读并列见mayIssueRules/mayIssueRules2的wide参数；第8、17条的指定权已按135号含计划单列市）；地方实施办法的内容不在本办法" }
  (
    @RuleGauge.Deepen.Basics.Body.tier,
    @RuleGauge.Deepen.Basics.mayIssueRules2)

@[legal_model] def ruleMOF101011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 11, "条文"⟩,
      "发布主体应当确保其在不同媒体发布的同一政府采购信息内容一致。在不同媒体发布的同一政府采购信息内容、时间不一致的，以在中国政府采购网或者其省级分网发布的信息为准。同时在中国政府采购网和省级分网发布的，以在中国政府采购网上发布的信息为准。"⟩
    methods := [.literal, .systematic]
    conclusion := "交叉检验同版不同媒体日期对期限影响"
    scopeNote := "仅剩判断：两条公告是否属“同一政府采购信息”（事实认定）；第1款内容不一致按第16条第2款处理（inconsistent_warned）；第2款“为准”默认按发布主体提交给该媒体的版本（prevailing，媒体擅改的版本不是发布主体发布的信息），字面读法 .displayed 作开关（律师清单第47条）" }
  @RuleGauge.Deepen.Basics.art11Follows

@[legal_model] def ruleMOF101016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 16, "条文"⟩,
      "采购人或者其委托的采购代理机构未依法在指定媒体上发布政府采购项目信息的，依照政府采购法实施条例第六十八条追究法律责任。采购人或者其委托的采购代理机构存在其他违反本办法规定行为的，由县级以上财政部门依法责令限期改正，给予警告，对直接负责的主管人员和其他直接责任人员，建议其行政主管部门或者有关机关依法依规处理，并予通报。"⟩
    methods := [.literal, .systematic]
    conclusion := "项目信息未依法发布按条例68条与其他违反本办法行为警告改正两款可并行"
    scopeNote := "仅剩判断：采购人或代理机构是否“未依法”发布、是否存在其他违反本办法行为（事实认定）、处理建议与通报的具体内容（交行政主管部门）；第1款经条例第68条转政府采购法第71、78条可并处罚款，第2款无罚款（omission_may_fine）" }
  @RuleGauge.Deepen.Basics.omissionEffect

@[legal_model] def ruleGPL002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 2, "条文"⟩,
      "在中华人民共和国境内进行的政府采购适用本法。本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为。政府集中采购目录和采购限额标准依照本法规定的权限制定。本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等。本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等。本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等。本法所称服务，是指除货物和工程以外的其他政府采购对象。"⟩
    methods := [.literal, .systematic]
    conclusion := "境内、三类主体、财政性资金、目录以内或限额以上、有偿合同"
    scopeNote := "仅剩判断：标的是否为物品、是否属建设工程（事实认定）、合同是否有偿（事实认定）、列举外取得方式与工程行为（“等”）；目录与限额数额由有权机关公布，外部输入"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 7, "条文"⟩,
      "政府采购工程以及与工程建设有关的货物、服务，采用招标方式采购的，适用《中华人民共和国招标投标法》及其实施条例；采用其他方式采购的，适用政府采购法及本条例。前款所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、拆除、修缮等；所称与工程建设有关的货物，是指构成工程不可分割的组成部分，且为实现工程基本功能所必需的设备、材料等；所称与工程建设有关的服务，是指为完成工程所需的勘察、设计、监理等服务。政府采购工程以及与工程建设有关的货物、服务，应当执行政府采购政策。"⟩, .companionNorm, "工程及与工程有关货物服务的法律适用分流"⟩] }
  (
    @RuleGauge.Deepen.Basics.acquisition,
    @RuleGauge.Deepen.Basics.classifySubject,
    @RuleGauge.Deepen.Basics.gplWorks,
    @RuleGauge.Deepen.Basics.worksFor,
    @RuleGauge.Deepen.Basics.lawfulCatalogue)

@[legal_model] def ruleGPR007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 7, "条文"⟩,
      "政府采购工程以及与工程建设有关的货物、服务，采用招标方式采购的，适用《中华人民共和国招标投标法》及其实施条例；采用其他方式采购的，适用政府采购法及本条例。前款所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、拆除、修缮等；所称与工程建设有关的货物，是指构成工程不可分割的组成部分，且为实现工程基本功能所必需的设备、材料等；所称与工程建设有关的服务，是指为完成工程所需的勘察、设计、监理等服务。政府采购工程以及与工程建设有关的货物、服务，应当执行政府采购政策。"⟩
    methods := [.literal, .systematic]
    conclusion := "工程及与工程有关货物服务的法律适用分流"
    scopeNote := "仅剩判断：是否为工程不可分割的组成部分、是否为实现工程基本功能所必需、是否为完成工程所需的服务、装修拆除修缮是否与新建改建扩建相关（事实认定）；与工程有关的货物服务不招标时的方式入口为linkedNonTenderRoute（linked_nontender_no_route所示空档已由它补上）；第2款“前款所称工程”只管第1款招标时是否转招标投标法，不定是否政府采购工程；单独修缮仍是法第2条的工程，只是招标时不转招标投标法（standalone_repair_not_bidding_law_works、worksFor），两者不冲突" }
  (
    @RuleGauge.Deepen.Basics.gprWorks,
    @RuleGauge.Deepen.Basics.policyApplies)

@[legal_model] def ruleGPL006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 6, "条文"⟩,
      "政府采购应当严格按照批准的预算执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购额不超过批准预算"
    scopeNote := "仅剩判断：预算及其调整是否经批准（事实认定）；预算调整程序属预算法，不在本条" }
  (
    @RuleGauge.Deepen.Basics.currentBudget,
    @RuleGauge.Deepen.Basics.withinBudget)

@[legal_model] def ruleGPL007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 7, "条文"⟩,
      "政府采购实行集中采购和分散采购相结合。集中采购的范围由省级以上人民政府公布的集中采购目录确定。属于中央预算的政府采购项目，其集中采购目录由国务院确定并公布；属于地方预算的政府采购项目，其集中采购目录由省、自治区、直辖市人民政府或者其授权的机构确定并公布。纳入集中采购目录的政府采购项目，应当实行集中采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "集中与分散相结合、目录制定机关、目录内应集中采购"
    scopeNote := "仅剩判断：项目属中央预算还是地方预算、目录是否已公布（事实认定）" }
  @RuleGauge.Deepen.Basics.catalogueInForce

@[legal_model] def ruleGPR003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 3, "条文"⟩,
      "集中采购目录包括集中采购机构采购项目和部门集中采购项目。技术、服务等标准统一，采购人普遍使用的项目，列为集中采购机构采购项目；采购人本部门、本系统基于业务需要有特殊要求，可以统一采购的项目，列为部门集中采购项目。"⟩
    methods := [.literal, .systematic]
    conclusion := "两类集中采购目录项目的列入标准"
    scopeNote := "仅剩判断：技术服务等标准是否统一、是否普遍使用、是否有本部门本系统特殊要求、是否可以统一采购；两类标准同时满足时条文不排先后（basis_overlap）" }
  @RuleGauge.Deepen.Basics.basisCategory

@[legal_model] def ruleGPR005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 5, "条文"⟩,
      "省、自治区、直辖市人民政府或者其授权的机构根据实际情况，可以确定分别适用于本行政区域省级、设区的市级、县级的集中采购目录和采购限额标准。"⟩
    methods := [.literal, .systematic]
    conclusion := "省级可分省市县三级定目录和限额"
    scopeNote := "仅剩判断：省级政府“根据实际情况”是否分级确定（裁量）；具体数额外部输入" }
  @RuleGauge.Deepen.Basics.levelLimit

@[legal_model] def ruleGPL011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 11, "条文"⟩,
      "政府采购的信息应当在政府采购监督管理部门指定的媒体上及时向社会公开发布，但涉及商业秘密的除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "指定媒体公开及商业秘密除外"
    scopeNote := "仅剩判断：发布是否“及时”、信息是否涉及商业秘密（事实认定）；与101号第8条叠加的媒体要求见localPublished"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 8, "条文"⟩,
      "政府采购项目信息应当在省级以上人民政府财政部门指定的媒体上发布。采购项目预算金额达到国务院财政部门规定标准的，政府采购项目信息应当在国务院财政部门指定的媒体上发布。"⟩, .companionNorm, "省级以上或国务院财政部门指定媒体；第2款标准数额取财库〔2015〕135号500万元（地方分网推送中央主网），中央单位限额与公开招标数额取国办发〔2019〕55号"⟩] }
  (
    @RuleGauge.Deepen.Basics.localPublished,
    @RuleGauge.Deepen.Basics.localPublishedD)

@[legal_model] def ruleGPL012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 12, "条文"⟩,
      "在政府采购活动中，采购人员及相关人员与供应商有利害关系的，必须回避。供应商认为采购人员及相关人员与其他供应商有利害关系的，可以申请其回避。前款所称相关人员，包括招标采购中评标委员会的组成人员，竞争性谈判采购中谈判小组的组成人员，询价采购中询价小组的组成人员等。"⟩
    methods := [.literal, .systematic]
    conclusion := "利害关系回避与申请回避"
    scopeNote := "仅剩判断：利害关系事实（外部输入）、是否属“其他可能影响公平公正”的关系、列名外人员（如磋商小组）是否属“相关人员”（“等”，mustRecuse返回none）" }
  (
    @RuleGauge.Deepen.Basics.mustRecuse,
    @RuleGauge.Deepen.Basics.mayRequestRecusal)

@[legal_model] def ruleGPR026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 26, "条文"⟩,
      "政府采购法第三十条第三项规定的情形，应当是采购人不可预见的或者非因采购人拖延导致的；第四项规定的情形，是指因采购艺术品或者因专利、专有技术或者因服务的时间、数量事先不能确定等导致不能事先计算出价格总额。"⟩
    methods := [.literal, .systematic]
    conclusion := "紧急须不可预见或非采购人拖延、价格总额不能计算的原因"
    scopeNote := "仅剩判断：是否不可预见、是否因采购人拖延、价格总额能否事先计算（事实认定）、列举外原因是否属“等”（totalPriceGround返回待人工，negotiationFinding传为none）" }
  (
    @RuleGauge.Deepen.Basics.negotiationFinding,
    @RuleGauge.Deepen.Basics.withTotal)

@[legal_model] def ruleGPL017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 17, "条文"⟩,
      "集中采购机构进行政府采购活动，应当符合采购价格低于市场平均价格、采购效率更高、采购质量优良和服务良好的要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "价格低于市场平均且效率质量服务达标"
    scopeNote := "仅剩判断：市场价格样本的取得与代表性（外部输入）、采购效率是否更高、质量是否优良、服务是否良好" }
  @RuleGauge.Deepen.Basics.belowMarketAverage

@[legal_model] def ruleGPL018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 18, "条文"⟩,
      "采购人采购纳入集中采购目录的政府采购项目，必须委托集中采购机构代理采购；采购未纳入集中采购目录的政府采购项目，可以自行采购，也可以委托集中采购机构在委托的范围内代理采购。纳入集中采购目录属于通用的政府采购项目的，应当委托集中采购机构代理采购；属于本部门、本系统有特殊要求的项目，应当实行部门集中采购；属于本单位有特殊要求的项目，经省级以上人民政府批准，可以自行采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "目录内外组织形式、集中采购机构代理与单位自行采购例外"
    scopeNote := "仅剩判断：项目是否属通用项目、本部门本系统或本单位是否有特殊要求（事实与判断）；部门集中采购项目可否再委托代理机构法无明文，现模型取最严读法" }
  @RuleGauge.Deepen.Basics.selfApprovalOK

@[legal_model] def ruleGPL025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 25, "条文"⟩,
      "政府采购当事人不得相互串通损害国家利益、社会公共利益和其他当事人的合法权益；不得以任何手段排斥其他供应商参与竞争。供应商不得以向采购人、采购代理机构、评标委员会的组成人员、竞争性谈判小组的组成人员、询价小组的组成人员行贿或者采取其他不正当手段谋取中标或者成交。采购代理机构不得以向采购人行贿或者采取其他不正当手段谋取非法利益。"⟩
    methods := [.literal, .systematic]
    conclusion := "当事人串通、排斥竞争与行贿禁止"
    scopeNote := "仅剩判断：是否相互串通并损害国家利益、社会公共利益或其他当事人合法权益、是否排斥其他供应商、是否属“其他不正当手段”（事实定性）；代理机构向评审小组行贿、供应商向磋商小组行贿不在列名内，只能经兜底条款（agency_panel_gap）；供应商向磋商小组的评审专家行贿的处罚默认无明文不罚，向小组中的采购人代表行贿属GPL-077(四)向采购人行贿、照罚（supplierBriberyPunishable 的 buyerRep，律师清单第14条）" }
  (
    @RuleGauge.Deepen.Basics.briberyCovered,
    @RuleGauge.Deepen.Basics.briberyCoveredD,
    @RuleGauge.Deepen.Basics.supplierBriberyPunishable)

@[legal_model] def ruleGPR015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 15, "条文"⟩,
      "采购人、采购代理机构应当根据政府采购政策、采购预算、采购需求编制采购文件。采购需求应当符合法律法规以及政府采购政策规定的技术、服务、安全等要求。政府向社会公众提供的公共服务项目，应当就确定采购需求征求社会公众的意见。除因技术复杂或者性质特殊，不能确定详细规格或者具体要求外，采购需求应当完整、明确。必要时，应当就确定采购需求征求相关供应商、专家的意见。"⟩
    methods := [.literal, .systematic]
    conclusion := "公共服务征求公众意见与需求完整明确"
    scopeNote := "仅剩判断：采购需求是否符合法律法规及政府采购政策规定的技术、服务、安全等要求、是否属向社会公众提供的公共服务项目、是否因技术复杂或性质特殊不能确定详细规格、“必要时”是否征求供应商专家意见；征求公众意见同日视为在需求确定之前（解释）" }
  (
    @RuleGauge.Deepen.Basics.consultedInTime,
    @RuleGauge.Deepen.Basics.demandPreparedTimed)

end RuleGauge.Sources.Deepen.Basics

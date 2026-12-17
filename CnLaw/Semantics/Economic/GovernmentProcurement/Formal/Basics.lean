-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Publication
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Actors
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Contract

/-! 基础条款补形式化。

* 财政部令第101号《政府采购信息发布管理办法》第2、5、6、9、10、14、16–21条：
  适用时段与涉密分流、监管主体的层级、发布主体与指定媒体的责任分配、
  三类责任条款的后果清单。原文：https://www.gov.cn/zhengce/2019-11/27/content_5717201.htm
* 政府采购法第16条：集中采购机构的设立层级、组织形式与受托办理。
* 实施条例第13条：代理机构受托组织签约的时限，以及它与政府采购法第46条30日的衔接。
* 财库〔2015〕135号二（三）（https://www.gov.cn/gongbao/content/2015/content_2975896.htm ，2026-12-13 取得）：
  "地方预算单位的政府采购信息应当在省级（含计划单列市，下同）财政部门指定的媒体上公开。财政部指定的
  政府采购信息发布媒体包括中国政府采购网……省级财政部门应当将中国政府采购网地方分网作为本地区指定的
  政府采购信息发布媒体之一"——总网由财政部指定、地方分网由省级（含计划单列市）财政部门指定，
  计划单列市财政部门可以指定媒体。

日期一律是 YYYYMMDD 写成的自然数（只对合法日期比较大小有意义）；"工作日序号"沿用
`Publication.publishWithin` 的累计工作日口径。真实性、"必要措施"、是否涉密、是否授权等
事实认定一律作为外部布尔输入。 -/
namespace RuleGauge.Formal.Basics

open RuleGauge.Publication (Owner Kind Medium Supervisor Stamp Copies Follow)

/-! ## 一、适用时段（101号第2、19、21条） -/

/-- 101号第21条：本办法自2020年3月1日起施行。 -/
@[legal_model] def order101Start : Nat := 20200301

/-- 101号第21条：同时废止的财政部令第19号"2004年9月11日颁布实施"。 -/
@[legal_model] def order19Start : Nat := 20040911

/-- 某条政府采购信息的发布由哪部规章调整。`classifiedRules` = 第19条"依照国家有关规定执行"；
`unmodeled` = 19号令施行前，或19号令时段内的涉密项目（旧令原文未取，不作判断）。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Regime where
  | order101 | order19 | classifiedRules | unmodeled
  deriving DecidableEq, Repr

/-- 101号第2条（政府采购信息发布适用本办法）、第19条（涉密项目转国家有关规定）、
第21条（2020-03-01施行，19号令同日废止）。 -/
@[legal_model] def regime (ymd : Nat) (classified : Bool) : Regime :=
  if ymd < order101Start then
    if classified || ymd < order19Start then .unmodeled else .order19
  else if classified then .classifiedRules else .order101

/-- 与已有 `Publication.regular`（第19、21条入口）完全一致。 -/
theorem regime_regular (ymd : Nat) (c : Bool) :
    regime ymd c = .order101 ↔ Publication.regular ymd c = true := by
  unfold regime Publication.regular order101Start order19Start
  by_cases h : ymd < 20200301 <;> by_cases h2 : ymd < 20040911 <;> cases c <;>
    simp [h, h2] <;> omega

/-- 第21条的新旧衔接：非涉密信息自19号令施行日起，任何一天恰由一部规章调整，
既无空档也无重叠；分界点就是2020年3月1日。 -/
theorem succession (ymd : Nat) (h : order19Start ≤ ymd) :
    (regime ymd false = .order19 ↔ ymd < order101Start) ∧
    (regime ymd false = .order101 ↔ order101Start ≤ ymd) := by
  unfold regime order101Start order19Start at *
  by_cases a : ymd < 20200301 <;> by_cases b : ymd < 20040911 <;> simp [a, b] <;> omega

/-- 第19条：涉密项目在101号令时段内一律分流，任何日期都不会落到101号令的一般规则。 -/
theorem classified_never_101 (ymd : Nat) : regime ymd true ≠ .order101 := by
  unfold regime
  split <;> simp

/-- 边界算例与反向检验：2020-02-29 仍按19号令，2020-03-01 起按101号令；
同日涉密项目转国家有关规定。若把2020-03-02的信息按19号令审查，会被判错。 -/
theorem effective_boundary :
    regime 20200229 false = .order19 ∧ regime 20200301 false = .order101 ∧
    regime 20200301 true = .classifiedRules ∧ regime 20200302 false ≠ .order19 ∧
    regime 20040910 false = .unmodeled := by decide

/-! ## 二、层级与监管主体（101号第5、6、8、16、17、20条） -/

/-- 预算单位或人民政府的层级。`province` = 省、自治区、直辖市；`planCity` = 计划单列市；
`prefecture` = 其他设区的市、自治州一级。
已修正：补上 `planCity` 一级——101号第6条第2句"省级（自治区、直辖市、计划单列市）财政部门"
把计划单列市财政部门列为监管本市省级分网的省级部门（见 `platformTier`）。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Tier where
  | central | province | planCity | prefecture | county | township
  deriving DecidableEq, Repr

/-- 行政层级序号。计划单列市本身是设区的市（GPL 16"设区的市、自治州以上"、101号第16条
"县级以上"都覆盖它），记为 2；101号第6条把它当省级体现在 `platformTier`，第8、17条的指定权
按财库〔2015〕135号含计划单列市（`designatorOK`），第20条"省级"是否含它由 `mayIssueRules` 的 `wide` 两读。 -/
@[legal_model] def Tier.rank : Tier → Nat
  | .central => 0 | .province => 1 | .planCity => 2 | .prefecture => 2 | .county => 3
  | .township => 4

@[legal_model] def Tier.owner : Tier → Owner
  | .central => .central
  | _ => .local

/-- 101号第5条：中央预算单位由财政部监管（第1款），地方预算单位由本级财政部门监管（第2款）。
返回监管其信息发布活动的财政部门所在层级。 -/
@[legal_model] def infoSupervisor (unit : Tier) : Tier :=
  match unit.owner with
  | .central => .central
  | .local => unit

/-- 101号第8条第1款：中央预算单位在中国政府采购网发布，地方预算单位在所在行政区域的省级分网发布。 -/
@[legal_model] def channel (unit : Tier) : Medium :=
  match unit.owner with
  | .central => .national
  | .local => .provincial

/-- 101号第6条：财政部监管中国政府采购网，"省级（自治区、直辖市、计划单列市）财政部门"
监管省级分网——`planSite` = 该分网是计划单列市的分网，监管部门是计划单列市财政部门；
否则是省、自治区、直辖市财政部门。其他指定媒体由指定它的财政部门决定，条文未固定层级。 -/
@[legal_model] def platformTier (m : Medium) (planSite : Bool := false) : Option Tier :=
  match m with
  | .national => some .central
  | .provincial => some (if planSite then .planCity else .province)
  | .otherDesignated => none

/-- 已有 `Supervisor` 到层级的对应；`correspondingFinance`（"本级"）没有固定层级。 -/
@[legal_model] def supervisorTier : Supervisor → Option Tier
  | .ministry => some .central
  | .provincialFinance => some .province
  | .correspondingFinance => none

/-- 与已有 `Publication.platformController`（第6条）逐项一致。 -/
theorem platform_agrees (m : Medium) :
    (Publication.platformController m).bind supervisorTier = platformTier m := by
  cases m <;> rfl

/-- 与已有 `Publication.controller`（第5条）一致：只有中央预算单位归财政部。 -/
theorem controller_agrees (t : Tier) :
    Publication.controller t.owner = .ministry ↔ infoSupervisor t = .central := by
  cases t <;> decide

/-- 第5条与第6、8条的衔接：预算单位的信息发布监管部门（第5条）和它所用发布平台的
监管部门（第6、8条）只在三处重合：中央；省级单位用省的分网；计划单列市本级单位用本市分网
（`planSite`，第8条"所在行政区域"指哪个分网见 Deepen.Basics.plan_city_two_sites）。
其他设区的市、县、乡的预算单位，发布行为归本级财政部门管，平台却归省级财政部门管。 -/
theorem split_supervision (t : Tier) (planSite : Bool) :
    platformTier (channel t) planSite = some (infoSupervisor t) ↔
      t = .central ∨ (t = .province ∧ planSite = false) ∨ (t = .planCity ∧ planSite = true) := by
  cases t <;> cases planSite <;> decide

/-- 反向检验：旧定义没有计划单列市一级，计划单列市财政部门监管的本市分网被记成省财政部门监管；
现在本市分网的监管部门是计划单列市一级，省的分网仍是省级。 -/
theorem plan_site_supervisor :
    platformTier .provincial true = some .planCity ∧
    platformTier .provincial true ≠ some .province ∧
    platformTier .provincial = some .province := by decide

/-- 101号第16条第2款：责令改正、警告由"县级以上财政部门"作出。 -/
@[legal_model] def warnAuthority (t : Tier) : Bool := decide (t.rank ≤ 3)

/-- 字面落差：第5条第2款把"地方各级"财政部门列为本级预算单位的监管部门，第16条第2款的责令改正、
警告只授权"县级以上财政部门"。注意：这只是本项目层级编号（乡=4，县=3）上的计算结果——乡镇有没有
第5条意义上的"本级人民政府财政部门"（乡镇财政所是否算）完全在定理之外，是外部认定；只有认定有，
才谈得上这个落差。不证明原文有空档。 -/
theorem township_gap (t : Tier) :
    warnAuthority (infoSupervisor t) = false ↔ t = .township := by
  cases t <;> decide

/-- 一家发布媒体。`designator` 只对"其他指定媒体"有意义：作出指定的财政部门层级。 -/
@[legal_model] structure Outlet where
  medium : Medium
  designator : Option Tier
  deriving Repr

/-- 101号第8条第2款："省级以上财政部门指定"。财库〔2015〕135号二（三）写明"省级（含计划单列市，下同）
财政部门指定的媒体"，计划单列市财政部门可以指定。（修正：原来把"省级是否含计划单列市"做成 `wide` 两读，
135号已写明，收成一种。） -/
@[legal_model] def designatorOK (t : Tier) : Bool :=
  decide (t.rank ≤ 1) || t == .planCity

/-- 第8条第2款、第9条第2款：是否属于指定媒体。总网与省级分网由条文直接列入；
其他媒体按 `designatorOK`。 -/
@[legal_model] def Outlet.designated (o : Outlet) : Bool :=
  match o.medium with
  | .otherDesignated => o.designator.any designatorOK
  | _ => true

/-- 101号第17条：指定媒体违规时作处理的，是"实施指定行为的省级以上财政部门"。
总网与分网的指定行为见财库〔2015〕135号二（三）：总网由财政部指定（"财政部指定的政府采购信息发布媒体
包括中国政府采购网"），地方分网由省级（含计划单列市）财政部门指定为本地区指定媒体（`planSite` = 计划
单列市的分网）。结果与第6条的监管部门一致（`platformTier`）。
（修正：旧版说"总网、省级分网由谁实施指定行为本办法没有写"，并设 `.unwritten` 开关返回 none；
135号已写明，开关撤去，律师清单第49条撤回。） -/
@[legal_model] def sanctioner17 (o : Outlet) (planSite : Bool := false) : Option Tier :=
  match o.medium with
  | .otherDesignated => o.designator.filter designatorOK
  | m => platformTier m planSite

/-- 第8条第2款与第17条衔接：其他媒体凡属合法指定，就一定有第17条的处理机关，且在省级以上。 -/
theorem designated_has_sanctioner (o : Outlet) (h : o.medium = .otherDesignated) :
    o.designated = true ↔ ∃ d, sanctioner17 o = some d := by
  cases o with
  | mk m des =>
    subst h
    cases des with
    | none => simp [Outlet.designated, sanctioner17]
    | some d => cases hd : designatorOK d <;> simp [Outlet.designated, sanctioner17, hd]

/-- 第17条处理机关只能是财政部、省级财政部门或计划单列市财政部门（全称量化）。 -/
theorem sanctioner_provincial (o : Outlet) (p : Bool) (d : Tier) (h : sanctioner17 o p = some d) :
    d.rank ≤ 1 ∨ d = .planCity := by
  cases o with
  | mk m des =>
    cases m with
    | national => simp [sanctioner17, platformTier] at h; subst h; simp [Tier.rank]
    | provincial =>
      simp [sanctioner17, platformTier] at h; subst h; cases p <;> simp [Tier.rank]
    | otherDesignated =>
      simp [sanctioner17] at h
      obtain ⟨_, ok⟩ := h
      cases d <;> simp_all [designatorOK, Tier.rank]

/-- 设区的市（非计划单列市）财政部门"指定"的媒体不是指定媒体，也没有第17条处理机关；
总网的处理机关是财政部，省的分网是省级财政部门，计划单列市分网是计划单列市财政部门（135号二（三））。 -/
theorem prefecture_designation_void :
    (Outlet.mk .otherDesignated (some .prefecture)).designated = false ∧
    sanctioner17 ⟨.otherDesignated, some .prefecture⟩ = none ∧
    sanctioner17 ⟨.national, none⟩ = some .central ∧
    sanctioner17 ⟨.provincial, none⟩ = some .province ∧
    sanctioner17 ⟨.provincial, none⟩ true = some .planCity := by
  decide

/-- 反向检验（复核 r1 第2节）：计划单列市财政部门指定的媒体是合法指定媒体，第17条处理机关是计划单列市
财政部门（旧版窄读判"不是指定媒体"）。总网、分网的处理机关恒有（旧版 `.unwritten` 下为 none）。 -/
theorem plan_designation_valid :
    (Outlet.mk .otherDesignated (some .planCity)).designated = true ∧
    sanctioner17 ⟨.otherDesignated, some .planCity⟩ = some .planCity := by decide

theorem platforms_always_handled (o : Outlet) (p : Bool) (h : o.medium ≠ .otherDesignated) :
    (sanctioner17 o p).isSome = true := by
  cases o with
  | mk m d => cases m <;> simp_all [sanctioner17, platformTier]

/-- 101号第20条：可以制定具体实施办法的是"省级财政部门"（不含财政部）。是否含计划单列市财政部门
仍两读：135号的"（含计划单列市，下同）"说的是信息公开渠道，没有说制定实施办法；101号第6条括号只写在第6条。 -/
@[legal_model] def mayIssueRules (wide : Bool) (t : Tier) : Bool := t == .province || (wide && t == .planCity)

/-- 第20条的制定权窄于第8条第2款的指定权：两种读法下，凡能制定实施办法的都能指定媒体，
反过来财政部能指定媒体却不是第20条的主体；计划单列市能指定媒体，能否制定实施办法随读法；
其他设区的市以下两样都没有。 -/
theorem rules_narrower (w : Bool) (t : Tier) :
    (mayIssueRules w t = true → designatorOK t = true) ∧
    designatorOK .central = true ∧ mayIssueRules w .central = false ∧
    (mayIssueRules w .planCity = w ∧ designatorOK .planCity = true) ∧
    (2 ≤ t.rank → t ≠ .planCity → mayIssueRules w t = false ∧ designatorOK t = false) := by
  cases t <;> cases w <;> decide

/-! ## 三、发布主体与指定媒体的责任分配（101号第9、10、11、13、14条） -/

/-- 101号第9条两款涉及的主体，以及不负发布义务的供应商。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Actor where
  | finance | buyer | agency | network | subsite | otherMedia | supplier
  deriving DecidableEq, Repr

/-- 第9条第1款：发布主体 = 财政部门、采购人、受托采购代理机构。 -/
@[legal_model] def Actor.publisher : Actor → Bool
  | .finance | .buyer | .agency => true
  | _ => false

/-- 第9条第2款：指定媒体 = 总网、省级分网、省级以上财政部门指定的其他媒体。 -/
@[legal_model] def Actor.media : Actor → Bool
  | .network | .subsite | .otherMedia => true
  | _ => false

/-- 违反本办法时的责任条款：采购人、代理机构第16条，指定媒体第17条，财政部门第18条。 -/
@[legal_model] def liabilityArticle : Actor → Option Nat
  | .buyer | .agency => some 16
  | .network | .subsite | .otherMedia => some 17
  | .finance => some 18
  | .supplier => none

/-- 第9条的每一个义务主体在第16–18条都有对应的责任条款，没有义务主体落空；
两类义务主体不重叠。 -/
theorem duty_has_liability (a : Actor) :
    (a.publisher || a.media) = (liabilityArticle a).isSome ∧ !(a.publisher && a.media) = true := by
  cases a <;> decide

/-- 101号第10条：不得遗漏依法必须公开的事项。`required` 是外部给出的法定事项清单，
`items` 是公告实际载明的事项。 -/
@[legal_model] def omits (required items : List Nat) : Bool := required.any (fun r => !items.contains r)

theorem omits_iff (required items : List Nat) :
    omits required items = true ↔ ∃ r ∈ required, r ∉ items := by
  simp [omits]

/-- 补载事项不会造成遗漏（单调）。 -/
theorem omits_mono (required items more : List Nat) (h : ∀ x ∈ items, x ∈ more)
    (o : omits required more = true) : omits required items = true := by
  rw [omits_iff] at *
  obtain ⟨r, hr, hm⟩ := o
  exact ⟨r, hr, fun hi => hm (h r hi)⟩

/-- 同一条信息在一家指定媒体上的一次发布。 -/
@[legal_model] structure Delivery where
  medium : Medium
  /-- 发布主体提交的版本编号。 -/
  submitted : Nat
  /-- 外部认定：提交内容真实、准确、合法，且无虚假和误导性陈述（第9条第1款、第10条前半）。 -/
  truthful : Bool
  required : List Nat
  items : List Nat
  /-- 收到日、发布日（累计工作日序号）；未发布为 none。 -/
  received : Nat
  posted : Option Nat
  /-- 发布后每次观察到的版本；none = 已被删除。 -/
  shown : List (Option Nat)
  /-- 外部事实：变更或删除经发布主体授权（第14条"擅自"的反面）。 -/
  authorized : Bool
  deriving Repr

/-- 第9条第1款、第10条：发布主体一侧的违规。 -/
@[legal_model] def Delivery.publisherBreach (d : Delivery) : Bool := !d.truthful || omits d.required d.items

/-- 第14条：发布后未被篡改、删除或擅自修改。 -/
@[legal_model] def Delivery.intact (d : Delivery) : Bool := d.authorized || d.shown.all (· == some d.submitted)

/-- 第13条第2款：总网或省级分网超过收到后1个工作日才发布。其他指定媒体只有"及时"，
没有数字期限；尚未发布的也不在这里判断。 -/
@[legal_model] def Delivery.late (d : Delivery) : Bool :=
  match d.posted with
  | some p => Publication.publishWithin d.medium d.received p == some false
  | none => false

/-- 第9条第2款、第13、14条：指定媒体一侧的违规（只含可计算的部分）。 -/
@[legal_model] def Delivery.mediaBreach (d : Delivery) : Bool := !d.intact || d.late

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Side where | publisher | media
  deriving DecidableEq, Repr

/-- 第9条两款的责任分配。 -/
@[legal_model] def responsible (d : Delivery) : List Side :=
  (if d.publisherBreach then [.publisher] else []) ++ (if d.mediaBreach then [.media] else [])

/-- 第9条：内容真假归发布主体。媒体原样、按时发布了失实内容，只有发布主体负责。 -/
theorem false_content_publisher_only (d : Delivery) (t : d.truthful = false)
    (i : d.intact = true) (l : d.late = false) : responsible d = [.publisher] := by
  simp [responsible, Delivery.publisherBreach, Delivery.mediaBreach, t, i, l]

/-- 第9条第2款、第14条：发布主体提交的内容合规，媒体未经授权显示了别的版本或删掉了，
只有媒体负责。 -/
theorem tamper_media_only (d : Delivery) (t : d.truthful = true)
    (c : omits d.required d.items = false) (a : d.authorized = false)
    (v : Option Nat) (hv : v ∈ d.shown) (hne : v ≠ some d.submitted) :
    responsible d = [.media] := by
  have : d.intact = false := by
    simp only [Delivery.intact, a, Bool.false_or, List.all_eq_false]
    exact ⟨v, hv, by simpa using hne⟩
  simp [responsible, Delivery.publisherBreach, Delivery.mediaBreach, t, c, this]

/-- 反向检验：省级分网第0日收到、第2日才发，内容无误，也判媒体违规。 -/
theorem late_subsite_flagged :
    responsible ⟨.provincial, 7, true, [1,2], [1,2], 0, some 2, [some 7], false⟩ = [.media] ∧
    responsible ⟨.provincial, 7, true, [1,2], [1], 0, some 1, [some 7], false⟩ = [.publisher] := by
  decide

/-- 第11条第2款"以在中国政府采购网……发布的信息为准"的两种读法（律师清单第47条）。
`submitted` = 按发布主体提交给该媒体的版本：第2款紧接第1款"发布主体应当确保其在不同媒体发布的同一
政府采购信息内容一致"，处理的是发布主体自己发出的几个版本；媒体擅自修改后显示的版本不是发布主体
"发布的信息"（第9条第1款发布主体只对"其提供的"信息负责），擅改由第14、17条追究。
`displayed` = 按媒体实际显示的版本（字面读法，被篡改的版本也算）。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Prevail11 where
  | submitted | displayed
  deriving DecidableEq, Repr

/-- 某媒体上的版本：`submitted` 读法取发布主体提交的版本；`displayed` 读法取最后一次观察到的显示
版本（被删除或未观察到时 none）。 -/
@[legal_model] def Delivery.version (d : Delivery) (r : Prevail11) : Option Nat :=
  match r with
  | .submitted => some d.submitted
  | .displayed => d.shown.getLast?.join

/-- 101号第11条第2、3款：总网有就以总网为准，否则以省级分网为准；两者都没有时 none。 -/
@[legal_model] def prevailing (national regional : Option Delivery) (r : Prevail11 := .submitted) : Option Nat :=
  match national with
  | some d => d.version r
  | none => regional.bind (·.version r)

/-- 未被篡改（显示的就是提交的）时两种读法一致——分歧只出在媒体擅改。 -/
theorem prevail_readings_agree_if_intact (d : Delivery) (h : d.shown.getLast? = some (some d.submitted)) :
    d.version .submitted = d.version .displayed := by
  simp [Delivery.version, h]

/-- 复核报告 r1 第6节反例：发布主体提交第7版，总网擅改后显示第9版，分网显示第7版。旧版
`Publication.authoritative`（只看显示版本）取第9版；默认读法取发布主体提交的第7版，擅改归媒体负责
（`responsible` 只有媒体一方）。切 `.displayed` 回到字面读法。 -/
theorem tampered_national_submitted_prevails :
    let n : Delivery := ⟨.national, 7, true, [], [], 0, some 0, [some 9], false⟩
    let r : Delivery := ⟨.provincial, 7, true, [], [], 0, some 0, [some 7], false⟩
    (Publication.authoritative ⟨some ⟨0, 9⟩, some ⟨0, 7⟩, []⟩).map Stamp.payload = some 9 ∧
    prevailing (some n) (some r) = some 7 ∧
    prevailing (some n) (some r) .displayed = some 9 ∧
    responsible n = [.media] := by
  decide

/-- 一般形式：不论总网怎么显示，默认读法下以发布主体提交给总网的版本为准。 -/
theorem national_submitted_rules (d : Delivery) (reg : Option Delivery) :
    prevailing (some d) reg = some d.submitted := rfl

/-- `Publication.authoritative` 只看显示出来的副本：总网显示版本 q 与分网显示版本 p 不一致时取 q，
不管 q 是否是总网擅改的结果。它是"显示版本"读法（`Prevail11.displayed`）的计算，不是第11条第2款在
被篡改情形下的结论（修正：旧版把它说成"被篡改的版本优先"的空档）。 -/
theorem displayed_reference_takes_national (p q d1 d2 : Nat) (hq : q ≠ p) :
    let x : Copies := ⟨some ⟨d1, q⟩, some ⟨d2, p⟩, []⟩
    Publication.sameContent x = some false ∧
    (Publication.authoritative x).map Stamp.payload = some q ∧
    (Delivery.intact ⟨.national, p, true, [], [], d1, some d1, [some q], false⟩) = false := by
  simp [Publication.sameContent, Publication.authoritative, Publication.copies,
    Delivery.intact, hq, Ne.symm hq]

/-! ## 四、责任后果（101号第16、17、18条） -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Measure where
  | assess68 | correct | warning | recommendHandling | circulate | pursue | referCrime
  deriving DecidableEq, Repr

/-- 101号第16条：第1款项目信息未依法发布→按条例第68条；第2款其他违反本办法行为→
县级以上财政部门责令限期改正、警告、建议处理直接责任人员、通报。两款可并存。 -/
@[legal_model] def follows16 (kind : Kind) (omitted otherViolation : Bool) : List Measure :=
  (if kind == .project && omitted then [.assess68] else []) ++
  (if otherViolation then [.correct, .warning, .recommendHandling, .circulate] else [])

/-- 101号第17条：指定媒体违规→实施指定行为的财政部门责令限期改正、建议处理、通报。没有警告。 -/
@[legal_model] def follows17 (breach : Bool) : List Measure :=
  if breach then [.correct, .recommendHandling, .circulate] else []

/-- 101号第18条：财政部门及其工作人员违法违纪→追究相应责任；其中涉嫌犯罪的再移送。
两条路并行，移送不取代追责。 -/
@[legal_model] def follows18 (misconduct suspectedCrime : Bool) : List Measure :=
  if misconduct then .pursue :: (if suspectedCrime then [.referCrime] else []) else []

theorem follows16_routes (k : Kind) (o v : Bool) :
    (.assess68 ∈ follows16 k o v ↔ k = .project ∧ o = true) ∧
    (.warning ∈ follows16 k o v ↔ v = true) := by
  cases k <;> cases o <;> cases v <;> decide

/-- 第16条与第17条的差别：采购人、代理机构"其他违规"会被警告，指定媒体违规不会。 -/
theorem warning_asymmetry (b : Bool) (k : Kind) (o : Bool) :
    .warning ∉ follows17 b ∧ .warning ∈ follows16 k o true := by
  cases b <;> cases k <;> cases o <;> decide

/-- 与已有 `Publication.mediaLiability` 一致。 -/
theorem media_agrees (b : Bool) :
    Publication.mediaLiability b = some .mediaCorrection ↔ .correct ∈ follows17 b := by
  cases b <;> decide

/-- 第18条：移送必伴随追责；涉嫌犯罪不吞掉追责。反向检验：已有单值的
`Publication.financeLiability` 在涉罪时只给出移送，丢了追责这条路。 -/
theorem finance_routes (m c : Bool) :
    (.referCrime ∈ follows18 m c → .pursue ∈ follows18 m c) ∧
    (.referCrime ∈ follows18 m c ↔ m = true ∧ c = true) := by
  cases m <;> cases c <;> decide

theorem financeLiability_drops_pursuit :
    Publication.financeLiability true true = some .referSuspectedCrime ∧
    follows18 true true = [.pursue, .referCrime] := by decide

/-! ## 五、集中采购机构（政府采购法第16条） -/

/-- 集中采购机构的组织形式。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive LegalForm where
  | publicInstitution | enterprise | organ | other
  deriving DecidableEq, Repr

/-- GPL 16 第2、3句：设区的市、自治州以上人民政府设立（层级 ≤ prefecture），
"根据本级政府采购项目组织集中采购的需要"（`need`，外部认定），非营利（`nonprofit`）事业法人。 -/
@[legal_model] def centerLawful (gov : Tier) (form : LegalForm) (nonprofit need : Bool) : Bool :=
  decide (gov.rank ≤ 2) && form == .publicInstitution && nonprofit && need

/-- 设立层级门槛：县级（含不设区的市）、乡级政府设立的不是本条的集中采购机构。 -/
theorem center_tier (gov : Tier) (f : LegalForm) (n d : Bool)
    (h : centerLawful gov f n d = true) : gov.rank ≤ 2 := by
  simp [centerLawful] at h
  exact h.1.1.1

theorem county_center_unlawful (f : LegalForm) (n d : Bool) :
    centerLawful .county f n d = false ∧ centerLawful .township f n d = false := by
  simp [centerLawful, Tier.rank]

/-- 层级单调：某级政府可设，更高层级同样可设。 -/
theorem center_upward (t u : Tier) (f : LegalForm) (n d : Bool)
    (h : centerLawful t f n d = true) (hu : u.rank ≤ t.rank) : centerLawful u f n d = true := by
  simp [centerLawful] at h ⊢
  exact ⟨⟨⟨by omega, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- 反向检验：企业不能充当集中采购机构。 -/
theorem enterprise_not_center (t : Tier) (n d : Bool) :
    centerLawful t .enterprise n d = false := by
  simp [centerLawful]

/-- 与已有勾选表 `Route.centerEstablished` 一致（"根据委托办理"由下一条定理承担）。 -/
theorem center_agrees (t : Tier) (f : LegalForm) (n d : Bool) :
    centerLawful t f n d =
      Route.centerEstablished (decide (t.rank ≤ 2)) d n (f == .publicInstitution) true := by
  cases n <;> cases d <;> simp [centerLawful, Route.centerEstablished, Bool.and_comm]

/-- GPL 16 末句"根据采购人的委托办理采购事宜"：没有签订委托协议，集中采购机构的
任何代理行为都不合规（不论目录类别、自行采购批准与否）。 -/
theorem center_needs_mandate (cat : Route.Catalogue) (u ap : Bool) (m : Party.Mandate)
    (a : Party.AgentAct) (h : m.signed = false) : Party.actCompliant cat u ap m a = false := by
  simp [Party.actCompliant, Party.Mandate.specified, h]

/-! ## 六、代理机构组织签约（实施条例第13条第2句） -/

/-- GPR 13：代理机构"根据采购人委托在规定的时间内"组织签订合同。本函数按给定的期限最后一日
`stipulated` 判：未受托组织签约，本句无义务；未给出期限则待人工；尚未签约而今天已过期限的，已违反。
"规定的时间"按通常用法指法规规定的期限（法第46条的30日），条文没有说由委托协议另定；
带读法的入口见 `agentSigning46`。"及时协助验收"中的"及时"无数值，不在此判断。 -/
@[legal_model] def agentSigning (entrusted : Bool) (stipulated signed : Option Nat) (today : Nat) : Option Bool :=
  if !entrusted then some true
  else match stipulated with
    | none => none
    | some d =>
      match signed with
      | some s => some (decide (s ≤ d))
      | none => if d < today then some false else none

theorem no_entrustment_no_duty (st sg : Option Nat) (today : Nat) :
    agentSigning false st sg today = some true := rfl

/-- 反向检验：超过规定时间签约、或过期仍未签约，都判违反。 -/
theorem late_signing (d s today : Nat) (h : d < s) (ht : d < today) :
    agentSigning true (some d) (some s) today = some false ∧
    agentSigning true (some d) none today = some false := by
  simp [agentSigning, ht]
  omega

/-- 与 GPL 46 的衔接一：规定时间不晚于中标通知发出后第30日时，按规定时间签约必然满足 GPL 46。 -/
theorem within_mandate_within_46 (sent d s today : Nat) (hs : sent ≤ s) (hd : d ≤ sent + 30)
    (h : agentSigning true (some d) (some s) today = some true) :
    Fulfil.signingWindow sent s none = .timely := by
  simp [agentSigning] at h
  exact (Fulfil.ordinary_signing sent s).2 ⟨hs, by omega⟩

/-- 代理机构组织签约的期限读法（律师核对清单第50条）。
`statutory` = 条例第13条"规定的时间"就是法定期限：中标、成交通知书发出后第30日（法第46条），委托协议
另定的时间不是第13条的"规定的时间"（违反协议是合同问题）；`capped46` = 协议约定的时间、但不超过第30日；
`asStipulated` = 只看协议约定。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Mandate46 where
  | statutory | capped46 | asStipulated
  deriving DecidableEq, Repr

/-- 条例第13条与法第46条衔接后的签约判定。`sent` 为中标、成交通知书发出日（与 `stipulated`、`signed`、
`today` 同一日序轴）；其余同 `agentSigning`。第30日逢节假日的顺延（87号令第85条）不在此计算，
与无日历的 `Fulfil.signingWindow` 同。
（修正：旧默认 `capped46` 以"规定的时间来自委托协议"为前提，原文没有这个前提；默认改为 `statutory`。） -/
@[legal_model] def agentSigning46 (sent : Nat) (entrusted : Bool) (stipulated signed : Option Nat) (today : Nat)
    (reading : Mandate46 := .statutory) : Option Bool :=
  match reading with
  | .statutory => agentSigning entrusted (some (sent + 30)) signed today
  | .asStipulated => agentSigning entrusted stipulated signed today
  | .capped46 => agentSigning entrusted (stipulated.map (min · (sent + 30))) signed today

/-- 默认读法与无日历的法第46条判定一致：受托组织签约且已签约的，按时当且仅当在通知书发出后第30日内
（且不早于发出日时 `Fulfil.signingWindow` 判按时）。 -/
theorem statutory_matches_46 (sent s today : Nat) (st : Option Nat) (hs : sent ≤ s) :
    agentSigning46 sent true st (some s) today = some true ↔
      Fulfil.signingWindow sent s none = .timely := by
  rw [Fulfil.ordinary_signing]
  simp [agentSigning46, agentSigning]
  omega

/-- 反向检验：协议没写期限、第20日签约——旧默认（`capped46`）待人工，现在按法定期限判按时；
协议约定第10日、第20日签约——旧默认判违反第13条，现在不违反第13条（违反的是协议）。 -/
theorem statutory_examples :
    agentSigning46 0 true none (some 20) 40 = some true ∧
    agentSigning46 0 true none (some 20) 40 .capped46 = none ∧
    agentSigning46 0 true (some 10) (some 20) 40 = some true ∧
    agentSigning46 0 true (some 10) (some 20) 40 .capped46 = some false ∧
    agentSigning46 0 true (some 31) (some 31) 40 = some false := by decide

/-- 只看协议的读法与法第46条可以不一致：协议定第31日、第31日签约，按协议是按时，按法第46条不是。
这只是本项目两个定义（`agentSigning` 照协议、`Fulfil.signingWindow` 照30日）的对照，前提是协议可以定
"规定的时间"——原文没有这个前提，所以它不证明原文有冲突或空档（律师清单第50条撤回）。 -/
theorem mandate_cannot_extend_46 (sent today : Nat) :
    agentSigning true (some (sent + 31)) (some (sent + 31)) today = some true ∧
    Fulfil.signingWindow sent (sent + 31) none ≠ .timely := by
  refine ⟨by simp [agentSigning], ?_⟩
  rw [Ne, Fulfil.ordinary_signing]
  omega

end RuleGauge.Formal.Basics

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Formal.Basics

@[legal_model] def ruleMOF101021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 21, "条文"⟩,
      "本办法自2020年3月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2020年3月1日施行与19号令同日废止的无缝衔接"
    scopeNote := "19号令施行前及其条文内容不演算" }
  (
    @RuleGauge.Formal.Basics.order101Start,
    @RuleGauge.Formal.Basics.order19Start)

@[legal_model] def ruleMOF101002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 2, "条文"⟩,
      "政府采购信息发布，适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "适用本办法的时段与涉密分流（结合第19、21条）"
    scopeNote := "仅剩判断：某条信息是否属第3条所称政府采购信息（第3条用“等”，列举外种类须认定，见MOF101-003的Info.category）；19号令施行前及19号令时段内涉密项目的发布规则不属本办法，原文未取"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 19, "条文"⟩,
      "涉密政府采购项目信息发布，依照国家有关规定执行。"⟩, .relatedProvision, "涉密项目信息发布转国家有关规定"⟩,
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 21, "条文"⟩,
      "本办法自2020年3月1日起施行。"⟩, .relatedProvision, "2020年3月1日施行与19号令同日废止的无缝衔接"⟩] }
  @RuleGauge.Formal.Basics.regime

@[legal_model] def ruleGPL016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 16, "条文"⟩,
      "集中采购机构为采购代理机构。设区的市、自治州以上人民政府根据本级政府采购项目组织集中采购的需要设立集中采购机构。集中采购机构是非营利事业法人，根据采购人的委托办理采购事宜。"⟩
    methods := [.literal, .systematic]
    conclusion := "设区的市、自治州以上设立，非营利事业法人，凭采购人委托办理"
    scopeNote := "“组织集中采购的需要”为外部认定"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 17, "条文"⟩,
      "指定媒体违反本办法规定的，由实施指定行为的省级以上财政部门依法责令限期改正，对直接负责的主管人员和其他直接责任人员，建议其行政主管部门或者有关机关依法依规处理，并予通报。"⟩, .companionNorm, "媒体违规的处理机关（实施指定的省级以上财政部门）与后果清单"⟩,
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 20, "条文"⟩,
      "省级财政部门可以根据本办法制定具体实施办法。"⟩, .companionNorm, "仅省级财政部门可制定实施办法，窄于第8条指定权"⟩] }
  (
    @RuleGauge.Formal.Basics.Tier.rank,
    @RuleGauge.Formal.Basics.centerLawful)

@[legal_model] def ruleMOF101005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 5, "条文"⟩,
      "财政部指导和协调全国政府采购信息发布工作，并依照政府采购法律、行政法规有关规定，对中央预算单位的政府采购信息发布活动进行监督管理。地方各级人民政府财政部门（以下简称财政部门）对本级预算单位的政府采购信息发布活动进行监督管理。"⟩
    methods := [.literal, .systematic]
    conclusion := "中央预算单位归财政部、地方预算单位归本级财政部门（含计划单列市本级）；与第6、8条平台监管及第16条县级以上处罚权衔接"
    scopeNote := "仅剩判断：“指导和协调”无可计算内容；乡镇有没有第5条意义上的本级财政部门（乡镇财政所是否属“人民政府财政部门”）是外部认定，township_gap 只是层级编号上的计算，认定有时才有第16条处罚权落差"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 6, "条文"⟩,
      "财政部对中国政府采购网进行监督管理。省级（自治区、直辖市、计划单列市）财政部门对中国政府采购网省级分网进行监督管理。"⟩, .relatedProvision, "财政部监管总网、省级（自治区、直辖市、计划单列市）财政部门监管本级省级分网"⟩] }
  (
    @RuleGauge.Formal.Basics.Tier.owner,
    @RuleGauge.Formal.Basics.infoSupervisor,
    @RuleGauge.Formal.Basics.channel,
    @RuleGauge.Formal.Basics.platformTier,
    @RuleGauge.Formal.Basics.warnAuthority)

@[legal_model] def ruleMOF101006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 6, "条文"⟩,
      "财政部对中国政府采购网进行监督管理。省级（自治区、直辖市、计划单列市）财政部门对中国政府采购网省级分网进行监督管理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政部监管总网、省级（自治区、直辖市、计划单列市）财政部门监管本级省级分网"
    scopeNote := "仅剩判断：无；计划单列市一级在Tier中，本市分网由计划单列市财政部门监管（platformTier的planSite、siteSupervisor）；第8条分网归属见MOF101-008" }
  @RuleGauge.Formal.Basics.supervisorTier

@[legal_model] def ruleMOF101008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 8, "条文"⟩,
      "中央预算单位政府采购信息应当在中国政府采购网发布，地方预算单位政府采购信息应当在所在行政区域的中国政府采购网省级分网发布。除中国政府采购网及其省级分网以外，政府采购信息可以在省级以上财政部门指定的其他媒体同步发布。"⟩
    methods := [.literal, .systematic]
    conclusion := "地方本省分网与中央总网必发"
    scopeNote := "仅剩判断：其他媒体是否确经省级以上财政部门指定（事实认定）、计划单列市辖区内预算单位“所在行政区域”的分网指所属省还是计划单列市（两候选，siteFor返回none；plan_unit_alignment显示取计划单列市分网才与第5条监管部门一致）；“省级以上”含计划单列市已按财库〔2015〕135号二（三）“省级（含计划单列市，下同）财政部门指定的媒体”收成一种（designatorOK/provincialOrUp），原文 https://www.gov.cn/gongbao/content/2015/content_2975896.htm"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 20, "条文"⟩,
      "省级财政部门可以根据本办法制定具体实施办法。"⟩, .relatedProvision, "仅省级财政部门可制定实施办法，窄于第8条指定权"⟩,
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 17, "条文"⟩,
      "指定媒体违反本办法规定的，由实施指定行为的省级以上财政部门依法责令限期改正，对直接负责的主管人员和其他直接责任人员，建议其行政主管部门或者有关机关依法依规处理，并予通报。"⟩, .relatedProvision, "媒体违规的处理机关（实施指定的省级以上财政部门）与后果清单"⟩] }
  (
    @RuleGauge.Formal.Basics.designatorOK,
    @RuleGauge.Formal.Basics.Outlet.designated)

@[legal_model] def ruleMOF101017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 17, "条文"⟩,
      "指定媒体违反本办法规定的，由实施指定行为的省级以上财政部门依法责令限期改正，对直接负责的主管人员和其他直接责任人员，建议其行政主管部门或者有关机关依法依规处理，并予通报。"⟩
    methods := [.literal, .systematic]
    conclusion := "媒体违规的处理机关（实施指定的省级以上财政部门）与后果清单"
    scopeNote := "仅剩判断：指定媒体是否违反本办法（事实认定）；总网、地方分网的“实施指定行为”者按财库〔2015〕135号二（三）：总网财政部指定、地方分网省级（含计划单列市）财政部门指定（sanctioner17），原文 https://www.gov.cn/gongbao/content/2015/content_2975896.htm" }
  (
    @RuleGauge.Formal.Basics.sanctioner17,
    @RuleGauge.Formal.Basics.follows16,
    @RuleGauge.Formal.Basics.follows17)

@[legal_model] def ruleMOF101020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 20, "条文"⟩,
      "省级财政部门可以根据本办法制定具体实施办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "仅省级财政部门可制定实施办法，窄于第8条指定权"
    scopeNote := "仅剩判断：第20条“省级”是否含计划单列市（135号的“含计划单列市”说的是信息公开渠道、没说制定实施办法，第6条括号只写在第6条，两读并列见mayIssueRules/mayIssueRules2的wide参数；第8、17条的指定权已按135号含计划单列市）；地方实施办法的内容不在本办法" }
  @RuleGauge.Formal.Basics.mayIssueRules

@[legal_model] def ruleMOF101009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 9, "条文"⟩,
      "财政部门、采购人和其委托的采购代理机构（以下统称发布主体）应当对其提供的政府采购信息的真实性、准确性、合法性负责。中国政府采购网及其省级分网和省级以上财政部门指定的其他媒体（以下统称指定媒体）应当对其收到的政府采购信息发布的及时性、完整性负责。"⟩
    methods := [.literal, .systematic]
    conclusion := "发布主体对内容真实准确合法负责、指定媒体对及时完整负责的分配"
    scopeNote := "仅剩判断：发布主体提供的信息是否真实、准确、合法（事实认定）、其他指定媒体发布是否“及时”（无数值）" }
  (
    @RuleGauge.Formal.Basics.Actor.publisher,
    @RuleGauge.Formal.Basics.Actor.media,
    @RuleGauge.Formal.Basics.liabilityArticle,
    @RuleGauge.Formal.Basics.Delivery.late,
    @RuleGauge.Formal.Basics.responsible)

@[legal_model] def ruleMOF101010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 10, "条文"⟩,
      "发布主体发布政府采购信息不得有虚假和误导性陈述，不得遗漏依法必须公开的事项。"⟩
    methods := [.literal, .systematic]
    conclusion := "遗漏依法必须公开事项的集合判定及单调性"
    scopeNote := "仅剩判断：是否有虚假或误导性陈述（事实认定）；依法必须公开的事项清单由其他规定确定，作外部输入" }
  (
    @RuleGauge.Formal.Basics.omits,
    @RuleGauge.Formal.Basics.Delivery.publisherBreach)

@[legal_model] def ruleMOF101014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 14, "条文"⟩,
      "指定媒体应当加强安全防护，确保发布的政府采购信息不被篡改、不遗漏，不得擅自删除或者修改信息内容。"⟩
    methods := [.literal, .systematic]
    conclusion := "发布后不被篡改删除、不得擅自修改；与第11条第2款的衔接"
    scopeNote := "仅剩判断：是否“加强安全防护”（无数值）、删改是否经发布主体授权（事实认定）；媒体擅改的版本不按第11条第2款“为准”（prevailing 默认读法），擅改由第17条追究" }
  (
    @RuleGauge.Formal.Basics.Delivery.intact,
    @RuleGauge.Formal.Basics.Delivery.mediaBreach)

@[legal_model] def ruleMOF101011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 11, "条文"⟩,
      "发布主体应当确保其在不同媒体发布的同一政府采购信息内容一致。在不同媒体发布的同一政府采购信息内容、时间不一致的，以在中国政府采购网或者其省级分网发布的信息为准。同时在中国政府采购网和省级分网发布的，以在中国政府采购网上发布的信息为准。"⟩
    methods := [.literal, .systematic]
    conclusion := "交叉检验同版不同媒体日期对期限影响"
    scopeNote := "仅剩判断：两条公告是否属“同一政府采购信息”（事实认定）；第1款内容不一致按第16条第2款处理（inconsistent_warned）；第2款“为准”默认按发布主体提交给该媒体的版本（prevailing，媒体擅改的版本不是发布主体发布的信息），字面读法 .displayed 作开关（律师清单第47条）" }
  (
    @RuleGauge.Formal.Basics.Delivery.version,
    @RuleGauge.Formal.Basics.prevailing)

@[legal_model] def ruleMOF101018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 18, "条文"⟩,
      "财政部门及其工作人员在政府采购信息发布活动中存在懒政怠政、滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照《中华人民共和国政府采购法》《中华人民共和国公务员法》《中华人民共和国监察法》《中华人民共和国政府采购法实施条例》等国家有关规定追究相应责任；涉嫌犯罪的，依法移送有关国家机关处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "追究责任与涉罪移送并行"
    scopeNote := "仅剩判断：是否有懒政怠政、滥用职权、玩忽职守、徇私舞弊等违法违纪行为、是否涉嫌犯罪（事实认定）；所引各法的具体责任不属本条；已有financeLiability单值丢追责，已由follows18改正" }
  @RuleGauge.Formal.Basics.follows18

@[legal_model] def ruleGPR013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 13, "条文"⟩,
      "采购代理机构应当建立完善的政府采购内部监督管理制度，具备开展政府采购业务所需的评审条件和设施。采购代理机构应当提高确定采购需求，编制招标文件、谈判文件、询价通知书，拟订合同文本和优化采购程序的专业化服务水平，根据采购人委托在规定的时间内及时组织采购人与中标或者成交供应商签订政府采购合同，及时协助采购人对采购项目进行验收。"⟩
    methods := [.literal, .systematic]
    conclusion := "受托组织签约在规定时间内及其与GPL46三十日的衔接；内部制度与设施"
    scopeNote := "仅剩判断：内部监督管理制度是否“完善”、评审条件和设施是否具备、专业化服务水平、是否“及时”协助验收（无数值）；“规定的时间”按法定期限读即法第46条的30日（agentSigning46 默认 .statutory；委托协议另定的时间不是第13条的“规定的时间”，.capped46/.asStipulated 作开关）；第30日逢节假日顺延未接日历" }
  (
    @RuleGauge.Formal.Basics.agentSigning,
    @RuleGauge.Formal.Basics.agentSigning46)

end RuleGauge.Sources.Formal.Basics

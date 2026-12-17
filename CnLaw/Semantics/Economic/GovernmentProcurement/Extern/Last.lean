-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Extern.Contest
import CnLaw.Semantics.Economic.GovernmentProcurement.Extern.Route
import CnLaw.Semantics.Economic.GovernmentProcurement.Cross.Timeline

/-! 最后三行的外部原文补编（GPL-067、MOF94-019、MOF101-007）。核查日一律为 2026-12-13。

* GPL-067：国办发〔2000〕34号《国务院办公厅印发国务院有关部门实施招标投标活动行政监督的职责
  分工意见的通知》（2000-05-03；所附中央机构编制委员会办公室意见 2000-03-04），
  官方原文：2000年第20号国务院公报 https://www.gov.cn/gongbao/content/2000/content_60239.htm 。
  部门名称一律按2000年文本（经贸、外经贸、信息产业、国家发展计划委员会等）。2018年机构改革后由
  哪个现行部门承接是判断，这里不做对应。未见该文件被宣布失效（国务院历次清理决定未逐份核对）。
  只编"三"（违法活动监督执法按行业、项目分工）与"一""二""五"中谁做什么；"四"（招标代理
  机构资格认定）不属对招标投标活动的监督，未编。
* MOF94-019：财政部令第94号第19条（五）"财政部规定的其他条件"。
  财政部令第94号 https://www.mof.gov.cn/gp/xxgkml/tfs/201801/t20180102_2791702.htm 。
  核查到的唯一相关文件：财库〔2007〕1号《财政部关于加强政府采购供应商投诉受理审查工作的通知》
  （2007-01-10，中国政府采购网标"有效"）
  https://www.ccgp.gov.cn/zcfg/mof/201311/t20131113_3591922.htm ；
  它不在财政部令第103号（第十三批，https://tfs.mof.gov.cn/caizhengbuling/202002/t20200211_3468472.htm ）
  和第114号（第十四批，https://tfs.mof.gov.cn/caizhengbuling/202401/t20240125_3927222.htm ）的
  废止失效目录中。它发布于第94号令之前，其中只有"四、涉密事项的投诉要提供依据"是第94号令本身
  没有写的；它是否属第94号令第19条（五）所称"其他条件"是判断。
* MOF101-007：财政部令第101号第7条"政府采购信息应当按照财政部规定的格式编制"
  https://www.gov.cn/zhengce/2019-11/27/content_5717201.htm （2020-03-01 施行）；
  财办库〔2020〕50号通知只写"自2020年7月1日起按照本格式规范编制发布"，无过渡条款
  https://www.gov.cn/zhengce/zhengceku/2020-03/26/content_5495661.htm 。
  财库〔2015〕135号 https://www.gov.cn/gongbao/content/2015/content_2975896.htm 无附件，
  只在二（四）列各类公告的"内容"；财库〔2020〕10号的意向公开参考文本只用于 2020-07-01 起实施
  的项目 https://www.gov.cn/zhengce/zhengceku/2020-03/11/content_5489882.htm 。
  未找到 2020-03-01 至 06-30 可适用的财政部格式文件。律师核对清单第112条记了这个空档。 -/
namespace RuleGauge.Extern.Last

open RuleGauge.Extern.Contest (Route67 Matter67 Body67 supervisor67)

/-! ## 一、GPL-067：国办发〔2000〕34号的监督分工 -/

/-- 34号三列名的行业、项目类别。
`industry` = 工业（含内贸）；`building` = 各类房屋建筑及其附属设施的建造和与其配套的线路、管道、
设备的安装项目和市政工程项目；`importedMachinery` = 进口机电设备采购项目；
`unlisted` = 未列名的，"按现行的职责分工，分别由有关行政主管部门负责"，文本未点名部门。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Field34 where
  | industry | water | transport | railway | civilAviation | infoIndustry
  | building | importedMachinery | unlisted
  deriving DecidableEq, Repr

/-- 34号里出现的国务院部门，按2000年文本的称呼。`economicTrade` = 经贸；`construction` = 建设；
`foreignTrade` = 外经贸；`planning` = 国家发展计划委员会。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Dept34 where
  | economicTrade | water | transport | railway | civilAviation | infoIndustry
  | construction | foreignTrade | planning
  deriving DecidableEq, Repr

/-- 34号三：招标、投标、开标、评标、中标过程中违法活动的监督执法（并受理投诉）由谁负责。 -/
@[legal_model] def enforcer34 : Field34 → Option Dept34
  | .industry => some .economicTrade
  | .water => some .water
  | .transport => some .transport
  | .railway => some .railway
  | .civilAviation => some .civilAviation
  | .infoIndustry => some .infoIndustry
  | .building => some .construction
  | .importedMachinery => some .foreignTrade
  | .unlisted => none

/-- 列名的八类各对应一个部门，互不重复：同一部门不会被分到两类。 -/
theorem enforcer34_injective (a b : Field34) (d : Dept34)
    (ha : enforcer34 a = some d) (hb : enforcer34 b = some d) : a = b := by
  cases a <;> cases b <;> simp_all [enforcer34] <;> subst ha <;> simp_all

/-- 国家发展计划委员会不负责任何一类的监督执法；未列名的类别文本没点名部门（`none`）。 -/
theorem planning_not_enforcer (f : Field34) : enforcer34 f ≠ some .planning := by
  cases f <;> simp [enforcer34]

theorem unlisted_only_none (f : Field34) : enforcer34 f = none ↔ f = .unlisted := by
  cases f <;> simp [enforcer34]

/-- 34号一、二、五规定的其他职责。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Duty34 where
  /-- 一：指导和协调全国招投标工作。 -/
  | coordinate
  /-- 一：指定发布招标公告的报刊、信息网络或其他媒介。 -/
  | designateMedia
  /-- 五：组织国家重大建设项目稽察特派员，对其工程招投标监督检查。 -/
  | majorProjects
  /-- 二：审批可行性研究报告时核准招标方式和国家出资项目的招标范围。 -/
  | approveMethod
  /-- 三末句：监督中发现的问题，及时通知项目审批部门（按类别）。 -/
  | notifyApprover (f : Field34)
  /-- 三末句：根据情况依法暂停项目执行或者暂停资金拨付。 -/
  | suspend
  /-- 三：违法活动的监督执法，按类别。 -/
  | enforce (f : Field34)
  deriving DecidableEq, Repr

/-- 履职主体：34号点名的部门，或项目审批部门（文本未点名具体部门）。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Holder34 where
  | dept (d : Dept34)
  | approver
  deriving DecidableEq, Repr

@[legal_model] def holder34 : Duty34 → Option Holder34
  | .coordinate | .designateMedia | .majorProjects => some (.dept .planning)
  | .approveMethod | .suspend => some .approver
  | .notifyApprover f | .enforce f => (enforcer34 f).map .dept

/-- 暂停项目执行或资金拨付只能由项目审批部门作出；监督执法部门的义务是通知，通知人与执法人
是同一部门。 -/
theorem suspend_by_approver_only (f : Field34) :
    holder34 .suspend = some .approver ∧ holder34 (.enforce f) ≠ some .approver ∧
      holder34 (.notifyApprover f) = holder34 (.enforce f) := by
  refine ⟨rfl, ?_, rfl⟩
  cases f <;> simp [holder34, enforcer34]

/-- 34号部门 → 招标投标法实施条例第4条（`Extern.Contest.supervisor67`）的角色：国家计委
对应"发展改革部门"，其余对应"有关行业部门"。 -/
@[legal_model] def body34 : Dept34 → Body67
  | .planning => .development
  | _ => .sector

/-- 衔接：34号的分工是条例第4条"按照规定的职责分工"的细化——每一类违法活动的执法部门都落在
条例第4条的"行业部门"角色，指导协调落在"发展改革部门"，两处都不落到财政部门。 -/
theorem refines_gpr4 (f : Field34) (d : Dept34) (h : enforcer34 f = some d) :
    supervisor67 .tenderWorks .conduct = some (body34 d) ∧
      supervisor67 .tenderWorks .coordination = some (body34 .planning) ∧
      body34 d ≠ .finance := by
  have : d ≠ .planning := fun e => planning_not_enforcer f (e ▸ h)
  refine ⟨?_, rfl, ?_⟩
  · cases d <;> simp_all [body34, supervisor67]
  · cases d <;> simp [body34]

/-- 34号一、五与条例第4条第1款同向：指导协调、国家重大建设项目工程招投标的监督检查都在
国家发展计划委员会（条例称"国务院发展改革部门"），不在任何行业部门。 -/
theorem planning_duties_gpr4 :
    holder34 .coordinate = some (.dept .planning) ∧
      holder34 .majorProjects = some (.dept .planning) ∧
      body34 .planning = .development ∧
      supervisor67 .tenderWorks .coordination = some .development := by
  decide

/-- 一个项目可能同时落入几类（外部认定，列表）。全部类别都列名且指向同一部门时才有结论；
有未列名的类别、或指向不同部门时，文本没写谁优先，返回 `none`。 -/
@[legal_model] def lead34 (fs : List Field34) : Option Dept34 :=
  match fs.map enforcer34 with
  | [] => none
  | x :: xs => if xs.all (· == x) then x else none

theorem lead34_sound (fs : List Field34) (d : Dept34) (h : lead34 fs = some d) :
    ∀ f ∈ fs, enforcer34 f = some d := by
  intro f hf
  unfold lead34 at h
  split at h
  · contradiction
  rename_i x xs hm
  split at h
  · rename_i hall
    subst h
    have hmem : enforcer34 f ∈ fs.map enforcer34 := List.mem_map_of_mem hf
    rw [hm] at hmem
    rcases List.mem_cons.mp hmem with e | e
    · exact e
    · have := List.all_eq_true.mp hall _ e
      simpa using this
  · contradiction

theorem lead34_single (f : Field34) : lead34 [f] = enforcer34 f := by
  cases f <;> rfl

/-- 空档（文本未定先后）：工业项目的进口机电设备采购，"工业"与"进口机电设备"两类都对得上，
分别指向经贸与外经贸；房屋建筑项目里的进口机电设备采购同理。34号没写交叉时由谁负责。 -/
theorem import_overlap_unresolved :
    lead34 [.industry, .importedMachinery] = none ∧
      lead34 [.building, .importedMachinery] = none ∧
      enforcer34 .industry ≠ enforcer34 .importedMachinery := by
  decide

/-- 交叉时谁负责。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Reading121 where
  /-- 进口机电设备采购项目是按采购对象划出的专门一类，优先于按行业划分的类别：外经贸。 -/
  | importSpecific
  /-- 文本未定先后，`none`（即 `lead34` 原样）。 -/
  | undetermined
  deriving DecidableEq, Repr

-- 建议口径（律师清单第121条，待律师确认）：项目同时属进口机电设备采购和其他类别时，由外经贸行政主管部门（2000年称呼）负责；另一读法：`r := .undetermined`
@[legal_model] def lead34D (fs : List Field34) (r : Reading121 := .importSpecific) : Option Dept34 :=
  match r with
  | .importSpecific => if fs.contains .importedMachinery then some .foreignTrade else lead34 fs
  | .undetermined => lead34 fs

/-- 不涉及进口机电设备时，口径参数不起作用。 -/
theorem lead34D_no_import (fs : List Field34) (r : Reading121)
    (h : fs.contains .importedMachinery = false) : lead34D fs r = lead34 fs := by
  cases r
  · simp only [lead34D, h, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- 反向检验：同属一个部门的重复标注不影响结论；未列名类别混入即无结论。 -/
theorem lead34_examples :
    lead34 [.building, .building] = some .construction ∧
      lead34 [.water, .unlisted] = none ∧ lead34 [] = none := by
  decide

/-- 34号只分国务院有关部门的职责；地方的分工按招标投标法实施条例第4条第2款由县级以上地方
人民政府另定（34号末段也允许省级政府制定办法），作为外部输入 `localRule`。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Level34 where
  | central | local
  deriving DecidableEq, Repr

@[legal_model] def enforcerAt (lvl : Level34) (localRule : Field34 → Option Dept34) (f : Field34) :
    Option Dept34 :=
  match lvl with
  | .central => enforcer34 f
  | .local => localRule f

/-- 中央层级的结论不受地方规定影响；地方层级完全取外部规定，34号不替地方作答。 -/
theorem central_ignores_local (r r' : Field34 → Option Dept34) (f : Field34) :
    enforcerAt .central r f = enforcerAt .central r' f ∧ enforcerAt .local r f = r f :=
  ⟨rfl, rfl⟩

/-- 衔接 GPL-067 的典型情形：招标方式的政府采购房屋建筑工程，投标违法由建设行政主管部门
（2000年称呼）监督执法，财政部门只管政策执行（`Extern.Contest.finance_tender_policy_only`）。 -/
theorem gp_building_tender :
    enforcer34 .building = some .construction ∧
      supervisor67 .tenderWorks .conduct = some (body34 .construction) ∧
      supervisor67 .tenderWorks .policy = some .finance := by
  decide

/-! ## 二、MOF94-019（五）：财政部规定的其他条件 -/

/-- 第（五）项的一个条件：对一份投诉作出判定。 -/
@[legal_model] abbrev Other94 := RuleGauge.Contest.Complaint → Bool

/-- 第（五）项是否满足：列表里每一项都满足。 -/
@[legal_model] def item5 (cs : List Other94) (z : RuleGauge.Contest.Complaint) : Bool := cs.all (· z)

/-- 截至 2026-12-13，未查到第94号令施行后财政部另行规定的受理条件：列表为空。
财政部一旦出台规定（或认定财库〔2007〕1号属于此项），把条件填进这个列表。 -/
@[legal_model] def mofOther94 : List Other94 := []

/-- 把第（五）项接进已有受理流程（`Contest.intake` 读 `otherRequired`）。 -/
@[legal_model] def withOther (cs : List Other94) (z : RuleGauge.Contest.Complaint) :
    RuleGauge.Contest.Complaint :=
  { z with otherRequired := item5 cs z }

/-- 列表为空时，第（五）项不增加任何要求：受理条件只剩渠道、同一事项未经处理、联合投诉签署
一致、不超出质疑范围（其余前四项在 `paper`、`challenge`、期限里另判）。 -/
theorem empty_list_four_items (z : RuleGauge.Contest.Complaint) :
    (withOther mofOther94 z).conditions =
      (z.properChannel && z.fresh && RuleGauge.Contest.united z.members z.signers &&
        RuleGauge.Contest.withinScope z.prior.issues
          (if z.hasAnswer then z.answerIssues else []) z.issues) := by
  simp [withOther, mofOther94, item5, RuleGauge.Contest.Complaint.conditions,
    RuleGauge.Contest.Complaint.fresh, RuleGauge.Contest.Complaint.hasAnswer]
  rfl

/-- 列表为空时，受理结论与"第（五）项视为满足"完全相同。 -/
theorem empty_list_intake (cal : RuleGauge.Contest.Calendar) (z : RuleGauge.Contest.Complaint)
    (c : RuleGauge.Contest.Cure) :
    RuleGauge.Contest.intake cal (withOther mofOther94 z) c =
      RuleGauge.Contest.intake cal { z with otherRequired := true } c := rfl

/-- 受理时，前四项都已满足：质疑依法（`challenge = proceed`；按律师清单第26条建议口径受理时不复查
质疑函字段，故为 `challenge … .review false`）、投诉书合格（`paper`）、
在期限内（`postBy`）、同一事项未经处理（`fresh`）。 -/
theorem empty_list_accept_needs_four {cal : RuleGauge.Contest.Calendar}
    {z : RuleGauge.Contest.Complaint} {c : RuleGauge.Contest.Cure}
    (h : RuleGauge.Contest.intake cal (withOther mofOther94 z) c = .accept) :
    RuleGauge.Contest.challenge cal z.prior .review false = .proceed ∧ z.paper = true ∧
      z.fresh = true ∧
      ∃ r e, RuleGauge.Contest.due cal z.prior.filed.received .reply = some r ∧
        RuleGauge.Contest.due cal r .complaint = some e ∧
        RuleGauge.Contest.postBy (RuleGauge.Contest.complaintStart z r) e z.filed = true := by
  obtain ⟨hp, hpa, hc, _, r, e, hr, he, _, hpost⟩ := RuleGauge.Contest.intake_gate h
  have hf : z.fresh = true := by
    simp only [withOther, RuleGauge.Contest.Complaint.conditions, Bool.and_eq_true] at hc
    exact hc.1.1.2
  exact ⟨hp, hpa, hf, r, e, hr, he, hpost⟩

/-- 加条件只会收紧：多一项条件下能受理的，少一项也能受理。 -/
theorem more_conditions_narrow (c : Other94) (cs : List Other94)
    (z : RuleGauge.Contest.Complaint)
    (h : (withOther (c :: cs) z).conditions = true) : (withOther cs z).conditions = true := by
  simp only [withOther, item5, RuleGauge.Contest.Complaint.conditions, Bool.and_eq_true,
    List.all_cons] at h ⊢
  obtain ⟨⟨⟨⟨hp, ⟨_, hall⟩⟩, hf⟩, hu⟩, hw⟩ := h
  exact ⟨⟨⟨⟨hp, hall⟩, hf⟩, hu⟩, hw⟩

/-- 反向检验（`Cross.demoComplaint 42` 是第42日按期提交的投诉）：若把 `otherRequired` 当成
需另行证明而填 false，旧流程不予受理；按"财政部未另行规定"接入后，同一投诉受理。 -/
theorem unknown_fifth_no_longer_rejects :
    RuleGauge.Contest.intake RuleGauge.Cross.demoCal
        { RuleGauge.Cross.demoComplaint 42 with otherRequired := false } .first = .reject ∧
      RuleGauge.Contest.intake RuleGauge.Cross.demoCal
        (withOther mofOther94
          { RuleGauge.Cross.demoComplaint 42 with otherRequired := false }) .first = .accept := by
  decide +kernel

/-- 一旦列表里有一项该投诉不满足的条件，同一投诉不予受理。 -/
theorem filled_list_bites :
    RuleGauge.Contest.intake RuleGauge.Cross.demoCal
      (withOther [fun _ => false] (RuleGauge.Cross.demoComplaint 42)) .first = .reject := by
  decide +kernel

/-- 候选（是否适用属判断）：财库〔2007〕1号四"投诉事项属于有关法律、法规和规章规定处于保密阶段
的事项，财政部门应当要求投诉人提供信息来源或有效证据，否则，应当认定为无效投诉事项"。
按投诉事项逐项剔除，不是整份投诉的条件，所以不放进 `Other94` 列表。
`secret i`：事项 i 处于保密阶段（外部认定）；`sourced i`：已提供信息来源或有效证据。 -/
@[legal_model] def validIssues2007 (secret sourced : Nat → Bool) (issues : List Nat) : List Nat :=
  issues.filter (fun i => !secret i || sourced i)

theorem secret_unsourced_dropped (secret sourced : Nat → Bool) (issues : List Nat) (i : Nat)
    (hs : secret i = true) (hn : sourced i = false) : i ∉ validIssues2007 secret sourced issues := by
  simp [validIssues2007, hs, hn]

theorem no_secret_unchanged (secret sourced : Nat → Bool) (issues : List Nat)
    (h : ∀ i ∈ issues, secret i = false) : validIssues2007 secret sourced issues = issues := by
  unfold validIssues2007
  rw [List.filter_eq_self]
  intro i hi
  simp [h i hi]

/-! ## 三、MOF101-007：2020-03-01 至 06-30 无可适用的财政部格式 -/

/-- 101号第7条下的格式结论。`pre101`：101号令施行前（不归本条）；`noFormat`：无可适用的财政部
格式，既不判合格也不判不合格。 -/
@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive FormatVerdict where
  | pre101 | noFormat | ok | fail
  deriving DecidableEq, Repr

@[legal_model] def formatVerdict (d : Nat) (f : RuleGauge.Extern.Route.Form) (x : RuleGauge.Extern.Route.Facts)
    (items : List RuleGauge.Extern.Route.Item) : FormatVerdict :=
  if d < 20200301 then .pre101
  else if d < 20200701 then .noFormat
  else if RuleGauge.Extern.Route.complete f x items then .ok else .fail

/-- 空档期内（2020-03-01 至 06-30）：101号令已施行，格式结论一律"无可适用格式"，与栏目
填了什么无关。 -/
theorem window_no_format (d : Nat) (h1 : 20200301 ≤ d) (h2 : d < 20200701)
    (f : RuleGauge.Extern.Route.Form) (x : RuleGauge.Extern.Route.Facts)
    (items : List RuleGauge.Extern.Route.Item) :
    RuleGauge.Publication.regular d false = true ∧ formatVerdict d f x items = .noFormat := by
  refine ⟨by simp [RuleGauge.Publication.regular]; omega, ?_⟩
  have a : ¬ d < 20200301 := by omega
  simp [formatVerdict, a, h2]

/-- 空档期以外结论不受影响：2020-07-01 起与已有 `formatOK`（50号格式）逐一相同；
101号令施行前归 `pre101`，与 `Publication.regular` 一致。 -/
theorem outside_window_unchanged (d : Nat) (f : RuleGauge.Extern.Route.Form)
    (x : RuleGauge.Extern.Route.Facts) (items : List RuleGauge.Extern.Route.Item) :
    (20200701 ≤ d →
      (formatVerdict d f x items = .ok ↔ RuleGauge.Extern.Route.formatOK d f x items = some true) ∧
      (formatVerdict d f x items = .fail ↔
        RuleGauge.Extern.Route.formatOK d f x items = some false)) ∧
    (d < 20200301 → formatVerdict d f x items = .pre101 ∧
      RuleGauge.Publication.regular d false = false) := by
  constructor
  · intro h
    have h1 : ¬ d < 20200301 := by omega
    have h2 : ¬ d < 20200701 := by omega
    have h3 : RuleGauge.Extern.Route.formatInForce d = true := by
      simp [RuleGauge.Extern.Route.formatInForce]; omega
    cases hc : RuleGauge.Extern.Route.complete f x items <;>
      simp [formatVerdict, RuleGauge.Extern.Route.formatOK, h1, h2, h3, hc]
  · intro h
    refine ⟨by simp [formatVerdict, h], ?_⟩
    simp [RuleGauge.Publication.regular]; omega

/-- 空档期（2020-03-01 至 06-30）格式一项怎么算。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive WindowReading where
  /-- 没有可适用的财政部格式，就没有格式上的不合格：格式一项按满足计。 -/
  | noFormatNoDefect
  /-- 格式一项无结论，其他项都合格时整体 `none`（原来的做法）。 -/
  | undetermined
  /-- 把财库〔2015〕135号二（四）各类公告的"内容"当作第7条的"格式"：`contentOK` 为该公告是否
      载明135号列的内容（外部核对）。 -/
  | ck135 (contentOK : Bool)
  deriving DecidableEq, Repr

-- 建议口径（律师清单第112、123条，待律师确认）：空档期无可适用格式，格式一项不判不合格；135号只列内容、无格式附件，不算第7条的"格式"；另一读法：`w := .undetermined` 或 `w := .ck135 b`
/-- 101号第7、9、10条合成：格式只是 `Publication.prepared` 的一个合取项。空档期内按 `w` 处理格式
一项；真实性、合法性、误导、遗漏等任何一项不合格，仍确定编制不合格。 -/
@[legal_model] def preparedAt (d : Nat) (f : RuleGauge.Extern.Route.Form) (x : RuleGauge.Extern.Route.Facts)
    (items : List RuleGauge.Extern.Route.Item) (disc acc law mis omitted : Bool)
    (w : WindowReading := .noFormatNoDefect) : Option Bool :=
  match formatVerdict d f x items with
  | .pre101 => none
  | .ok => some (RuleGauge.Publication.prepared true disc acc law mis omitted)
  | .fail => some false
  | .noFormat =>
    match w with
    | .noFormatNoDefect => some (RuleGauge.Publication.prepared true disc acc law mis omitted)
    | .undetermined =>
      if RuleGauge.Publication.prepared true disc acc law mis omitted then none else some false
    | .ck135 b => some (RuleGauge.Publication.prepared b disc acc law mis omitted)

theorem window_other_defect_still_fails (d : Nat) (h1 : 20200301 ≤ d) (h2 : d < 20200701)
    (f : RuleGauge.Extern.Route.Form) (x : RuleGauge.Extern.Route.Facts)
    (items : List RuleGauge.Extern.Route.Item) (disc acc law omitted : Bool) (w : WindowReading) :
    preparedAt d f x items disc acc law true omitted w = some false := by
  cases w <;> simp [preparedAt, (window_no_format d h1 h2 f x items).2, RuleGauge.Publication.prepared]

/-- 空档期内其他各项都合格的公告：默认口径（第112、123条建议口径）判编制合格；原来的无结论
（`.undetermined`）仍可切回；按135号内容核对时，结论随 `contentOK`。 -/
theorem window_clean_undetermined (d : Nat) (h1 : 20200301 ≤ d) (h2 : d < 20200701)
    (f : RuleGauge.Extern.Route.Form) (x : RuleGauge.Extern.Route.Facts)
    (items : List RuleGauge.Extern.Route.Item) (b : Bool) :
    preparedAt d f x items true true true false false = some true ∧
    preparedAt d f x items true true true false false .undetermined = none ∧
    preparedAt d f x items true true true false false (.ck135 b) = some b := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [preparedAt, (window_no_format d h1 h2 f x items).2, RuleGauge.Publication.prepared]

/-- 反向检验：缺"售价"栏的招标公告（`Extern.Route.no_price_fails` 的同一组栏目），
2020-06-15 发布 → 无可适用格式（不判不合格）；2020-07-01 发布 → 不合格；2020-02-28 → 101号令前。 -/
theorem no_price_by_date :
    let items : List RuleGauge.Extern.Route.Item := [.projectName, .budget, .requirement,
      .performancePeriod, .consortium, .qualification, .docAccess, .submission, .opening,
      .noticePeriod, .buyerInfo, .projectContact]
    formatVerdict 20200615 .tender {} items = .noFormat ∧
      formatVerdict 20200701 .tender {} items = .fail ∧
      formatVerdict 20200228 .tender {} items = .pre101 := by
  decide

end RuleGauge.Extern.Last

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Extern.Last

@[legal_model] def ruleGPL067 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 67, "条文"⟩,
      "依照法律、行政法规的规定对政府采购负有行政监督职责的政府有关部门，应当按照其职责分工，加强对政府采购活动的监督。"⟩
    methods := [.literal, .systematic]
    conclusion := "有职责的行政监督与财政职权分开；发现违法通报财政(条例第65条)；国办发〔2000〕34号三按行业和项目类别分配违法活动的监督执法（2000年部门名称）及一、二、五的指导协调、核准招标方式、暂停项目或资金、重大项目稽察"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Last.enforcer34,
    @RuleGauge.Extern.Last.holder34,
    @RuleGauge.Extern.Last.body34,
    @RuleGauge.Extern.Last.lead34,
    @RuleGauge.Extern.Last.lead34D,
    @RuleGauge.Extern.Last.enforcerAt)

@[legal_model] def ruleMOF94019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 19, "条文"⟩,
      "投诉人应当根据本办法第七条第二款规定的信息内容，并按照其规定的方式提起投诉。投诉人提起投诉应当符合下列条件：（一）提起投诉前已依法进行质疑；（二）投诉书内容符合本办法的规定；（三）在投诉有效期限内提起投诉；（四）同一投诉事项未经财政部门投诉处理；（五）财政部规定的其他条件。"⟩
    methods := [.literal, .systematic]
    conclusion := "依法质疑时限同一事项未经处理；未依法质疑只认主体不符、逾期；同环节重复质疑交人工核（verifyRepeated）；第（五）项财政部规定的其他条件作外部条件列表（截至2026-12-13为空）"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Last.item5,
    @RuleGauge.Extern.Last.mofOther94,
    @RuleGauge.Extern.Last.withOther,
    @RuleGauge.Extern.Last.validIssues2007)

@[legal_model] def ruleMOF101007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 7, "条文"⟩,
      "政府采购信息应当按照财政部规定的格式编制。"⟩
    methods := [.literal, .systematic]
    conclusion := "财办库〔2020〕50号13种公告格式的必备栏目与附条件栏目（项目编号、最高限价、代理机构、磋商开启、采购文件已公告、书面推荐、中标供应商身份、更正中标供应商）；与87号令第13条八项、条例第21条、第38条、87号令第69条公告期限、101号第3条信息分类衔接"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Last.formatVerdict,
    @RuleGauge.Extern.Last.preparedAt)

end RuleGauge.Sources.Extern.Last

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Time
import CnLaw.Semantics.Economic.GovernmentProcurement.LowPrice
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Procedure

namespace RuleGauge.Publication

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Owner where | central | local
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Kind where | project | oversight
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Medium where | national | provincial | otherDesignated
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Supervisor where | ministry | provincialFinance | correspondingFinance
  deriving DecidableEq, Repr

@[legal_model] def controller : Owner → Supervisor
  | .central => .ministry
  | .local => .correspondingFinance

@[legal_model] def platformController : Medium → Option Supervisor
  | .national => some .ministry
  | .provincial => some .provincialFinance
  | .otherDesignated => none

@[legal_model] def regular (dateYMD : Nat) (classified : Bool) : Bool :=
  dateYMD ≥ 20200301 && !classified

@[legal_model] def prepared (format discoverable accurate lawful misleading omitted : Bool) :=
  format && discoverable && accurate && lawful && !misleading && !omitted

@[legal_model] structure MediumAudit where
  identity : Bool
  secure : Bool
  complete : Bool
  unauthorizedChange : Bool
  feePublisher : Nat
  feeReader : Nat
  deriving Repr

@[legal_model] def preserved (x : MediumAudit) :=
  x.identity && x.secure && x.complete && !x.unauthorizedChange

@[legal_model] def free (x : MediumAudit) := x.feePublisher == 0 && x.feeReader == 0

theorem publicFree (x : MediumAudit) (h : free x = true) : x.feeReader = 0 := by
  simp [free] at h
  exact h.2

/-- Cumulative workday indices. Day-of-receipt is zero elapsed days.
    "Other" media have no one-day safe harbour inferred by this rule. -/
@[legal_model] def publishWithin (m : Medium) (received posted : Nat) : Option Bool :=
  if posted < received then none
  else if m == .otherDesignated then none else some (decide (posted ≤ received+1))

theorem networkBoundary (r : Nat) :
    publishWithin .national r (r+1) = some true ∧
    publishWithin .provincial r (r+2) = some false ∧
    publishWithin .otherDesignated r (r+2) = none := by simp [publishWithin]

/-- Same notice, same event, same version. The regional field refers to
    the competent provincial subsite. Payload ids describe content equality.
    Each site is observed at most once. -/
@[legal_model] structure Stamp where
  day : Nat
  payload : Nat
  deriving Repr, DecidableEq

@[legal_model] structure Copies where
  national : Option Stamp
  regional : Option Stamp
  other : List Stamp
  deriving Repr

@[legal_model] def copies (x : Copies) := x.national.toList ++ x.regional.toList ++ x.other

@[legal_model] def properChannel (who : Owner) (x : Copies) : Bool :=
  match who with
  | .central => x.national.isSome
  | .local => x.regional.isSome

@[legal_model] def designatedFirst (x : Copies) := Tender.firstPublication ((copies x).map Stamp.day)

/-- Article 101-11 reference, not proof of the publisher's compliance.
    Joint online publication is assumed to be within the rule's scope. -/
@[legal_model] def authoritative (x : Copies) : Option Stamp :=
  match x.national with
  | some s => some s
  | none => x.regional

@[legal_model] def sameContent (x : Copies) :=
  match authoritative x with
  | none => none
  | some s => some ((copies x).all (fun q => q.payload == s.payload))

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Finding where
  | special | missingChannel | missingStamp | divergent (first primary : Nat)
  | sameDay (day : Nat)
  deriving Repr, DecidableEq

@[legal_model] def lookup (date : Nat) (secret : Bool) (who : Owner) (x : Copies) : Finding :=
  if !regular date secret then .special
  else if !properChannel who x then .missingChannel
  else match designatedFirst x, authoritative x with
  | some first, some ref =>
    if first == ref.day then .sameDay first else .divergent first ref.day
  | _,_ => .missingStamp

theorem nationalWins (n : Stamp) (p : Option Stamp) (rest : List Stamp) :
    authoritative ⟨some n,p,rest⟩ = some n := rfl

theorem correctChannelHasReference (o : Owner) (x : Copies) (h : properChannel o x = true) :
    ∃ t, authoritative x = some t ∧ t ∈ copies x := by
  cases en : x.national with
  | some n => exact ⟨n,by simp [authoritative,en],by simp [copies,en]⟩
  | none =>
    cases ep : x.regional with
    | some p => exact ⟨p,by simp [authoritative,en,ep],by simp [copies,en,ep]⟩
    | none => cases o <;> simp [properChannel,en,ep] at h

theorem centralCannotSubstitute (p : Stamp) (others : List Stamp) :
    properChannel .central ⟨none,some p,others⟩ = false := rfl

theorem localCannotSubstitute (n : Stamp) (others : List Stamp) :
    properChannel .local ⟨some n,none,others⟩ = false := rfl

theorem primaryNotEarlier (x : Copies) (s : Stamp) (d : Nat)
    (h : authoritative x = some s) (e : designatedFirst x = some d) :
    d ≤ s.day := by
  have m : s ∈ copies x := by
    cases en : x.national <;> simp [authoritative,en] at h
    · simp [copies,en,h]
    · simp [copies,en,h]
  have day : s.day ∈ (copies x).map Stamp.day := List.mem_map.mpr ⟨s,m,rfl⟩
  unfold designatedFirst Tender.firstPublication at e
  have lower := (Audit.minimum_spec (List.ne_nil_of_mem day)).2 _ day
  simpa [Audit.minimum,e] using lower

/-- Only for a notice that also governs the document notice period. The file
    receipt branch and earlier knowledge are not inferred from these stamps. -/
@[legal_model] def noticeEnd (cal : Contest.Calendar) (start : Nat) : Option Nat :=
  (Contest.available cal start [] false)[4]?

/-- Last challenge day counted from the statutory notice-end date only (GPR 53,
MOF94 11). An earlier actual-knowledge date does not shorten it here; in
`Contest.challenge` that case goes to manual review. `_actual` is kept for callers. -/
@[legal_model] def challengeEnd (cal : Contest.Calendar) (start : Nat) (_actual : Option Nat) : Option Nat := do
  let last ← noticeEnd cal start
  let origin := Contest.trigger (.fileNoticeEnd last) none
  Contest.due cal origin .challenge

@[legal_model] def window (cal : Contest.Calendar) (x : Copies) (actual : Option Nat) : Option (Nat × Nat) := do
  let first ← designatedFirst x
  let primary ← authoritative x
  let a ← challengeEnd cal first actual
  let b ← challengeEnd cal primary.day actual
  return (a,b)

/-- Closed-form test for an all-working-day axis and no actual earlier
    knowledge. A strict gap has exactly the specified half-open disagreement. -/
@[legal_model] def upper (workStart : Nat) := workStart + 5 + 7

theorem sensitivity (a b filed : Nat) (ab : a ≤ b) :
    (decide (filed ≤ upper a) != decide (filed ≤ upper b)) = true ↔
      a + 12 < filed ∧ filed ≤ b + 12 := by
  unfold upper
  by_cases ha : filed ≤ a + 5 + 7 <;> by_cases hb : filed ≤ b + 5 + 7 <;>
    simp [ha,hb] <;> omega

theorem width (a b : Nat) : upper b - upper a = b - a := by
  unfold upper
  omega

@[legal_model] def staggered : Copies := ⟨none, some ⟨1,8⟩, [⟨0,8⟩]⟩

theorem sameTextDifferentClocks :
    sameContent staggered = some true ∧
    lookup 20260601 false .local staggered = .divergent 0 1 ∧
    window (List.replicate 20 true) staggered none = some (12,13) ∧
    -- earlier actual knowledge no longer shortens the window (was (11,11))
    window (List.replicate 20 true) staggered (some 4) = some (12,13) ∧
    window (List.replicate 12 true) staggered none = none := by decide +kernel

/-- Staggered calendar dates can also collapse onto the same counted day. -/
theorem interveningRestDay :
    window (true :: false :: List.replicate 20 true) staggered none = some (13,13) := by
  decide +kernel

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Follow where
  | assess68 | warnAndCorrect | mediaCorrection | staffDiscipline | referSuspectedCrime
  deriving DecidableEq, Repr

@[legal_model] def buyerLiability (kind : Kind) (omitted violation : Bool) : Option Follow :=
  if kind == .project && omitted then some .assess68
  else if violation then some .warnAndCorrect else none

@[legal_model] def mediaLiability (breach : Bool) : Option Follow :=
  if breach then some .mediaCorrection else none

@[legal_model] def financeLiability (misconduct suspectedCrime : Bool) : Option Follow :=
  if suspectedCrime then some .referSuspectedCrime
  else if misconduct then some .staffDiscipline else none

theorem omittedNotGeneralWarning (other : Bool) : buyerLiability .project true other = some .assess68 :=
  rfl

/-- 101号第16条, both paragraphs. `buyerLiability` gives only the route for the
    omission itself. Paragraph 2 covers "其他违反本办法规定行为": when such a
    separate violation is also found, its warning-and-correction route applies
    as well, alongside the 实施条例第68条 assessment for the omission. -/
@[legal_model] def buyerFollows (kind : Kind) (omitted otherViolation : Bool) : List Follow :=
  (if kind == .project && omitted then [Follow.assess68] else []) ++
  (if otherViolation then [Follow.warnAndCorrect] else [])

theorem both_paragraphs_accumulate :
    buyerFollows .project true true = [.assess68, .warnAndCorrect] ∧
    buyerFollows .project true false = [.assess68] ∧
    buyerFollows .oversight true true = [.warnAndCorrect] := by decide

theorem follows_extends_liability (k : Kind) (o v : Bool) (f : Follow)
    (h : buyerLiability k o v = some f) : f ∈ buyerFollows k o v := by
  unfold buyerLiability at h
  split at h
  · rename_i c; simp at h; subst h; simp [buyerFollows, c]
  · split at h
    · rename_i _ c; simp at h; subst h; simp [buyerFollows, c]
    · contradiction

end RuleGauge.Publication

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Publication

@[legal_model] def ruleMOF101005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 5, "条文"⟩,
      "财政部指导和协调全国政府采购信息发布工作，并依照政府采购法律、行政法规有关规定，对中央预算单位的政府采购信息发布活动进行监督管理。地方各级人民政府财政部门（以下简称财政部门）对本级预算单位的政府采购信息发布活动进行监督管理。"⟩
    methods := [.literal, .systematic]
    conclusion := "中央预算单位归财政部、地方预算单位归本级财政部门（含计划单列市本级）；与第6、8条平台监管及第16条县级以上处罚权衔接"
    scopeNote := "仅剩判断：“指导和协调”无可计算内容；乡镇有没有第5条意义上的本级财政部门（乡镇财政所是否属“人民政府财政部门”）是外部认定，township_gap 只是层级编号上的计算，认定有时才有第16条处罚权落差" }
  @RuleGauge.Publication.controller

@[legal_model] def ruleMOF101006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 6, "条文"⟩,
      "财政部对中国政府采购网进行监督管理。省级（自治区、直辖市、计划单列市）财政部门对中国政府采购网省级分网进行监督管理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政部监管总网、省级（自治区、直辖市、计划单列市）财政部门监管本级省级分网"
    scopeNote := "仅剩判断：无；计划单列市一级在Tier中，本市分网由计划单列市财政部门监管（platformTier的planSite、siteSupervisor）；第8条分网归属见MOF101-008" }
  @RuleGauge.Publication.platformController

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
  @RuleGauge.Publication.regular

@[legal_model] def ruleMOF101004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 4, "条文"⟩,
      "政府采购信息发布应当遵循格式规范统一、渠道相对集中、便于查找获得的原则。"⟩
    methods := [.literal, .systematic]
    conclusion := "格式和检索条件"
    scopeNote := "无可计算内容：原则性表述“格式规范统一、渠道相对集中、便于查找获得”，可判部分落在第7、8条"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 7, "条文"⟩,
      "政府采购信息应当按照财政部规定的格式编制。"⟩, .relatedProvision, "财办库〔2020〕50号13种公告格式的必备栏目与附条件栏目（项目编号、最高限价、代理机构、磋商开启、采购文件已公告、书面推荐、中标供应商身份、更正中标供应商）；与87号令第13条八项、条例第21条、第38条、87号令第69条公告期限、101号第3条信息分类衔接"⟩,
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 9, "条文"⟩,
      "财政部门、采购人和其委托的采购代理机构（以下统称发布主体）应当对其提供的政府采购信息的真实性、准确性、合法性负责。中国政府采购网及其省级分网和省级以上财政部门指定的其他媒体（以下统称指定媒体）应当对其收到的政府采购信息发布的及时性、完整性负责。"⟩, .relatedProvision, "发布主体对内容真实准确合法负责、指定媒体对及时完整负责的分配"⟩,
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 10, "条文"⟩,
      "发布主体发布政府采购信息不得有虚假和误导性陈述，不得遗漏依法必须公开的事项。"⟩, .relatedProvision, "遗漏依法必须公开事项的集合判定及单调性"⟩] }
  @RuleGauge.Publication.prepared

@[legal_model] def ruleMOF101009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 9, "条文"⟩,
      "财政部门、采购人和其委托的采购代理机构（以下统称发布主体）应当对其提供的政府采购信息的真实性、准确性、合法性负责。中国政府采购网及其省级分网和省级以上财政部门指定的其他媒体（以下统称指定媒体）应当对其收到的政府采购信息发布的及时性、完整性负责。"⟩
    methods := [.literal, .systematic]
    conclusion := "发布主体对内容真实准确合法负责、指定媒体对及时完整负责的分配"
    scopeNote := "仅剩判断：发布主体提供的信息是否真实、准确、合法（事实认定）、其他指定媒体发布是否“及时”（无数值）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 12, "条文"⟩,
      "指定媒体应当采取必要措施，对政府采购信息发布主体的身份进行核验。"⟩, .relatedProvision, "身份核验要求"⟩,
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 14, "条文"⟩,
      "指定媒体应当加强安全防护，确保发布的政府采购信息不被篡改、不遗漏，不得擅自删除或者修改信息内容。"⟩, .relatedProvision, "发布后不被篡改删除、不得擅自修改；与第11条第2款的衔接"⟩] }
  @RuleGauge.Publication.preserved

@[legal_model] def ruleMOF101015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 15, "条文"⟩,
      "指定媒体应当向发布主体免费提供信息发布服务，不得向市场主体和社会公众收取信息查阅费用。"⟩
    methods := [.literal, .systematic]
    conclusion := "发布者和查阅者两项收费为零"
    scopeNote := "仅计指定媒体法定两项服务" }
  @RuleGauge.Publication.free

@[legal_model] def ruleMOF101013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 13, "条文"⟩,
      "指定媒体应当及时发布收到的政府采购信息。中国政府采购网或者其省级分网应当自收到政府采购信息起1个工作日内发布。"⟩
    methods := [.literal, .systematic]
    conclusion := "总网省网自收到后一个工作日"
    scopeNote := "仅剩判断：其他指定媒体是否“及时”发布（第1款无数值）；总网、省级分网的1个工作日按累计工作日序号计，日历换算由调用方完成" }
  @RuleGauge.Publication.publishWithin

@[legal_model] def ruleMOF101011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 11, "条文"⟩,
      "发布主体应当确保其在不同媒体发布的同一政府采购信息内容一致。在不同媒体发布的同一政府采购信息内容、时间不一致的，以在中国政府采购网或者其省级分网发布的信息为准。同时在中国政府采购网和省级分网发布的，以在中国政府采购网上发布的信息为准。"⟩
    methods := [.literal, .systematic]
    conclusion := "交叉检验同版不同媒体日期对期限影响"
    scopeNote := "仅剩判断：两条公告是否属“同一政府采购信息”（事实认定）；第1款内容不一致按第16条第2款处理（inconsistent_warned）；第2款“为准”默认按发布主体提交给该媒体的版本（prevailing，媒体擅改的版本不是发布主体发布的信息），字面读法 .displayed 作开关（律师清单第47条）" }
  (
    @RuleGauge.Publication.copies,
    @RuleGauge.Publication.designatedFirst,
    @RuleGauge.Publication.authoritative,
    @RuleGauge.Publication.sameContent,
    @RuleGauge.Publication.lookup,
    @RuleGauge.Publication.window,
    @RuleGauge.Publication.upper,
    @RuleGauge.Publication.staggered)

@[legal_model] def ruleMOF101008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 8, "条文"⟩,
      "中央预算单位政府采购信息应当在中国政府采购网发布，地方预算单位政府采购信息应当在所在行政区域的中国政府采购网省级分网发布。除中国政府采购网及其省级分网以外，政府采购信息可以在省级以上财政部门指定的其他媒体同步发布。"⟩
    methods := [.literal, .systematic]
    conclusion := "地方本省分网与中央总网必发"
    scopeNote := "仅剩判断：其他媒体是否确经省级以上财政部门指定（事实认定）、计划单列市辖区内预算单位“所在行政区域”的分网指所属省还是计划单列市（两候选，siteFor返回none；plan_unit_alignment显示取计划单列市分网才与第5条监管部门一致）；“省级以上”含计划单列市已按财库〔2015〕135号二（三）“省级（含计划单列市，下同）财政部门指定的媒体”收成一种（designatorOK/provincialOrUp），原文 https://www.gov.cn/gongbao/content/2015/content_2975896.htm" }
  @RuleGauge.Publication.properChannel

@[legal_model] def ruleGPR053 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 53, "条文"⟩,
      "政府采购法第五十二条规定的供应商应知其权益受到损害之日，是指：（一）对可以质疑的采购文件提出质疑的，为收到采购文件之日或者采购文件公告期限届满之日；（二）对采购过程提出质疑的，为各采购程序环节结束之日；（三）对中标或者成交结果提出质疑的，为中标或者成交结果公告期限届满之日。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件取得公告届满过程结束结果公告届满分别起算；只从这些节点起算"
    scopeNote := "仅剩判断：第（一）项“收到采购文件之日”与“公告期限届满之日”在个案中适用哪一个（较晚节点不会使期限提前届满，due_later_start）、各采购程序环节何时结束、更早实际知情是否提前起算（默认交人工核，律师清单第25条）"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 52, "条文"⟩,
      "供应商认为采购文件、采购过程和中标、成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起七个工作日内，以书面形式向采购人提出质疑。"⟩, .companionNorm, "七工作日从法定应知节点起算；在应知日当天或之前（如中标公告期内）提出的质疑不判逾期；记载了更早实际知情日、按它算已晚的，默认交人工核（Knowledge.review）；另两种读法 Knowledge.statutory 只从应知节点起算、Knowledge.actual 按法第52条“知道”一支判逾期"⟩] }
  (
    @RuleGauge.Publication.noticeEnd,
    @RuleGauge.Publication.challengeEnd)

@[legal_model] def ruleMOF101003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 3, "条文"⟩,
      "本办法所称政府采购信息，是指依照政府采购有关法律制度规定应予公开的公开招标公告、资格预审公告、单一来源采购公示、中标（成交）结果公告、政府采购合同公告等政府采购项目信息，以及投诉处理结果、监督检查处理结果、集中采购机构考核结果等政府采购监管信息。"⟩
    methods := [.literal, .systematic]
    conclusion := "区分项目信息与监管信息"
    scopeNote := "仅剩判断：信息是否“依照政府采购有关法律制度规定应予公开”（由其他规定确定，外部输入）、列举外种类属项目信息还是监管信息（“等”，Info.category返回none）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 16, "条文"⟩,
      "采购人或者其委托的采购代理机构未依法在指定媒体上发布政府采购项目信息的，依照政府采购法实施条例第六十八条追究法律责任。采购人或者其委托的采购代理机构存在其他违反本办法规定行为的，由县级以上财政部门依法责令限期改正，给予警告，对直接负责的主管人员和其他直接责任人员，建议其行政主管部门或者有关机关依法依规处理，并予通报。"⟩, .relatedProvision, "项目信息未依法发布按条例68条与其他违反本办法行为警告改正两款可并行"⟩] }
  (
    @RuleGauge.Publication.buyerLiability,
    @RuleGauge.Publication.buyerFollows)

@[legal_model] def ruleMOF101017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 17, "条文"⟩,
      "指定媒体违反本办法规定的，由实施指定行为的省级以上财政部门依法责令限期改正，对直接负责的主管人员和其他直接责任人员，建议其行政主管部门或者有关机关依法依规处理，并予通报。"⟩
    methods := [.literal, .systematic]
    conclusion := "媒体违规的处理机关（实施指定的省级以上财政部门）与后果清单"
    scopeNote := "仅剩判断：指定媒体是否违反本办法（事实认定）；总网、地方分网的“实施指定行为”者按财库〔2015〕135号二（三）：总网财政部指定、地方分网省级（含计划单列市）财政部门指定（sanctioner17），原文 https://www.gov.cn/gongbao/content/2015/content_2975896.htm" }
  @RuleGauge.Publication.mediaLiability

@[legal_model] def ruleMOF101018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 18, "条文"⟩,
      "财政部门及其工作人员在政府采购信息发布活动中存在懒政怠政、滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照《中华人民共和国政府采购法》《中华人民共和国公务员法》《中华人民共和国监察法》《中华人民共和国政府采购法实施条例》等国家有关规定追究相应责任；涉嫌犯罪的，依法移送有关国家机关处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "追究责任与涉罪移送并行"
    scopeNote := "仅剩判断：是否有懒政怠政、滥用职权、玩忽职守、徇私舞弊等违法违纪行为、是否涉嫌犯罪（事实认定）；所引各法的具体责任不属本条；已有financeLiability单值丢追责，已由follows18改正" }
  @RuleGauge.Publication.financeLiability

end RuleGauge.Sources.Publication

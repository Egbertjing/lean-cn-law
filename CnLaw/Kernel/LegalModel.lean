import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TemporalValidity

/-! 具体法律模型的解释关联。
不加载全国抽取，也不判断解释的法律权威。 -/
namespace CnLaw

/-- 法律模型通过具体解释关联版本化法源，类型为实际模型判断而非抽取字段。 -/
structure LegalModel (α : Type) where
  reading : CnLaw.Interpretation.Reading LawSource.SourceText
  expected : α

namespace LegalModel
open LawSource

/-- 下游定位从解释的法源派生，不在作者模型中另填一份。 -/
def provision (m : LegalModel α) : Provision := m.reading.source.provision
def quotation (m : LegalModel α) : String := m.reading.source.quotation
def supporting (m : LegalModel α) : List SourceText := m.reading.supporting.map (·.source)
/-- 核验可从模型取得唯一且精确的辅助法源，而不要求专题另声明裸法源。
无对应端点或重复端点均不猜测。 -/
def supportingSource? (m : LegalModel α) (location : Provision) : Option SourceText :=
  match m.supporting.filter (·.provision == location) with
  | [source] => some source
  | _ => none

def supportingSource (m : LegalModel α) (location : Provision)
    (unique : (m.supportingSource? location).isSome = true := by decide) : SourceText :=
  (m.supportingSource? location).get unique

def readingCompleteness (m : LegalModel α) : Option Bool := some (m.reading.described && !m.quotation.trimAscii.isEmpty &&
    m.supporting.all (fun s => !s.quotation.trimAscii.isEmpty))

/-- 按统一版别身份查询这一组实际绑定的规则。只读取模型主法源，
不把解释的历史背景、配套法或其他辅助引文当作适用版本；同版多条候选不自动择一。
未建模、未登记和重复规则均不进入唯一结果；解释完整性及证据由既有独立检查处理。 -/
def ruleAtEdition? [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α)) (edition : β) : Option (LegalModel α) := do
  let ref ← family.reference? edition
  let [rule] := rules.filter (fun model =>
    model.provision.law == .registered ref.instrument &&
      model.provision.edition == ref.key) | none
  return rule

/-- 从实际绑定且唯一的规则派生可调用版本；不要求作者重复写版本名单。 -/
def supportedEditions [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α)) : List β :=
  family.registered.filterMap (fun (edition, _) =>
    if (ruleAtEdition? family rules edition).isSome then some edition else none)

/-- 受限版别的成员证明同时保证存在唯一规则；无须提供默认模型值。 -/
theorem supportedEdition_hasRule [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α)) (edition : β)
    (member : edition ∈ supportedEditions family rules) :
    (ruleAtEdition? family rules edition).isSome = true := by
  unfold supportedEditions at member
  obtain ⟨⟨version, named⟩, _, hit⟩ := List.mem_filterMap.mp member
  by_cases existsRule : (ruleAtEdition? family rules version).isSome = true
  · simp [existsRule] at hit
    subst edition
    exact existsRule
  · simp [existsRule] at hit

/-- 类型已限定实际绑定版别时，直接取得对应模型及其解释。 -/
def ruleAtSupportedEdition [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α))
    (edition : CnLaw.Edition.Selection (supportedEditions family rules)) : LegalModel α :=
  (ruleAtEdition? family rules edition.val).get
    (supportedEdition_hasRule family rules edition.val edition.property)

/-- 已限定版别的模型值，不需要默认值。 -/
def expectedAtSupportedEdition [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α))
    (edition : CnLaw.Edition.Selection (supportedEditions family rules)) : α :=
  (ruleAtSupportedEdition family rules edition).expected

/-- 外层 none 表示未取得唯一绑定；内层模型本身的未知或不适用值保留原义。 -/
def expectedAtEdition? [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α)) (edition : β) : Option α :=
  (ruleAtEdition? family rules edition).map (·.expected)

/-- 经登记的效力条款，一处来源可同时承载整体和局部效力事件。 -/
structure ReviewedValidity where
  source : SourceText
  expected : CnLaw.TemporalValidity.Directive
  effectOnly : Bool

/-- 法源及解释与登记效力相连；实际值只从登记对象取得。
作者不另行提供施行日期、效力窗口或重复比较函数。 -/
def validity (reading : CnLaw.Interpretation.Reading SourceText)
    (registered : ReviewedValidity) (_ : reading.source = registered.source) :
    LegalModel CnLaw.TemporalValidity.Directive :=
  ⟨reading, registered.expected⟩

/-- 既有版别事件中的一组条文变迁与前后原文。前后各为列表；
已登记的新增或删除可有单侧空表，未知变迁不构造本对象。 -/
structure ReviewedProvisionChange where
  event : CnLaw.Edition.Event
  change : CnLaw.Edition.Change
  before : List PositionedSource
  after : List PositionedSource
  recorded : change ∈ event.changes
  beforeMatches : before.map PositionedSource.position = change.before
  afterMatches : after.map PositionedSource.position = change.after
  addressesMatch : (before ++ after).all PositionedSource.addressMatches = true
  hasEndpoint : !(before ++ after).isEmpty = true

/-- 每个变迁端点的原文都进入解释证据，而不是只写两个条号。
这记录条文对应关系，不自动声称法律效果等价或修正适用于某个案件。 -/
def provisionChange (registered : ReviewedProvisionChange)
    (primary : Fin (registered.before ++ registered.after).length)
    (methods : List CnLaw.Interpretation.Method) (conclusion scopeNote : String) :
    LegalModel CnLaw.Edition.Change :=
  ⟨{ source := ((registered.before ++ registered.after).get primary).source,
      methods := methods,
      conclusion := conclusion,
      scopeNote := scopeNote,
      supporting := registered.before.map (fun s =>
        ⟨s.source, .historicalText, "登记的变迁前端点"⟩) ++
        registered.after.map (fun s =>
        ⟨s.source, .relatedProvision, "登记的变迁后端点"⟩) },
    registered.change⟩

/-- Compare the complete registered event, change group and pinned endpoint sources.
Proof-irrelevant fields need not be compared. -/
def ReviewedProvisionChange.sameRegistration (a b : ReviewedProvisionChange) : Bool :=
  a.event == b.event && a.change == b.change &&
    (a.before.map (fun p => (p.position,p.source))) ==
      (b.before.map (fun p => (p.position,p.source))) &&
    (a.after.map (fun p => (p.position,p.source))) ==
      (b.after.map (fun p => (p.position,p.source)))

/-- 验证登记沿革至少有一个精确端点属于该组实际规则的主法源，
或主法源同版的组成条文；历史辅助材料不能独自建立此关系。
跨法编纂的另一侧可以是外部法律，不会因此成为本组可调用版本。 -/
private def sameSourcePosition (a b : SourceText) (exact : Bool) : Bool :=
  if exact then a == b else a.provision == b.provision

def ReviewedProvisionChange.touchesRules (change : ReviewedProvisionChange)
    (rules : List (LegalModel α)) (exact : Bool := false) : Bool :=
  (change.before ++ change.after).any fun endpoint =>
    rules.any fun model =>
      sameSourcePosition endpoint.source model.reading.source exact ||
      model.reading.supporting.any fun s =>
        s.role == .relatedProvision &&
        s.source.provision.law == model.provision.law &&
        s.source.provision.edition == model.provision.edition &&
        sameSourcePosition endpoint.source s.source exact

/-- Each recorded change is connected to the actual model by a chain of
exact pinned endpoints. Intermediate or repealed editions need not have models.
Unrelated change groups are not silently attached. -/
private def ReviewedProvisionChange.endpoints (change : ReviewedProvisionChange) : List TextPosition :=
  change.change.before ++ change.change.after

private def ReviewedProvisionChange.reachable (seeds : List TextPosition)
    (changes : List ReviewedProvisionChange) : List TextPosition :=
  (List.range changes.length).foldl (fun known _ =>
    (known ++ changes.flatMap (fun change =>
      if change.endpoints.any known.contains then change.endpoints else [])).eraseDups) seeds.eraseDups

def ReviewedProvisionChange.lineageConnected (rules : List (LegalModel α))
    (changes : List ReviewedProvisionChange) (exact : Bool := false) : Bool :=
  let seeds := (changes.filter (fun change => change.touchesRules rules exact)).flatMap (·.endpoints)
  let reachable := ReviewedProvisionChange.reachable seeds changes
  changes.all (fun change => change.endpoints.any reachable.contains)

/-- Different printed addresses in one versioned problem need an explicit
registered chain joining their exact primary sources. Same-address cases still
require independent interpretation review; this is not a semantic equivalence test. -/
def ReviewedProvisionChange.coherentGroup (rules : List (LegalModel α))
    (changes : List ReviewedProvisionChange) (exact : Bool := false) : Bool :=
  let sources := rules.map (·.reading.source)
  let position (source : SourceText) := changes.flatMap (fun change =>
    (change.before ++ change.after).filterMap (fun endpoint =>
      if sameSourcePosition endpoint.source source exact then some endpoint.position else none))
  let connected (a b : SourceText) :=
    (a.provision.article == b.provision.article && a.provision.paragraph == b.provision.paragraph) ||
    (position b).any (ReviewedProvisionChange.reachable (position a) changes).contains
  let adjacent (i j : Nat) :=
    match sources[i]?, sources[j]? with
    | some a, some b => connected a b
    | _, _ => false
  let indices := List.range sources.length
  let reached := indices.foldl (fun known _ =>
    (known ++ indices.filter (fun i => known.any (adjacent i))).eraseDups) [0]
  !sources.isEmpty && indices.all reached.contains

/-- 一个版本化法律问题的统一模型。各规则通过主法源定位实际版本，
同一问题不能为一个版本提供多个相互竞争的规则而不说明选择依据。 -/
structure Versioned (β α : Type) [DecidableEq β] where
  family : CnLaw.Edition.Family β
  rules : List (LegalModel α)
  registeredUnique : (supportedEditions family rules).length = rules.length
  nonempty : rules.isEmpty = false
  /-- 已登记的条文级对应。空列表只是未提供沿革，不证明未继承。 -/
  lineage : List ReviewedProvisionChange
  connectedLineage : ReviewedProvisionChange.lineageConnected rules lineage = true
  coherentGroup : ReviewedProvisionChange.coherentGroup rules lineage = true
  /-- Optional case names solely for existing public projections. New declarations use generated names. -/
  projectionNames : List String
  validProjectionNames : projectionNames.isEmpty = true ∨ projectionNames.length = rules.length

/-- Names are optional public aliases selected by actual registered edition,
not by the ordinal of a case in an authored list. -/
def Versioned.namedProjectionMatches [DecidableEq β] (family : CnLaw.Edition.Family β)
    (reading : Interpretation.Reading SourceText) (edition : β) : Bool :=
  (family.reference? edition).any fun ref =>
    reading.source.provision.law == .registered ref.instrument &&
    reading.source.provision.edition == ref.key

def Versioned.namedProjectionValid [DecidableEq β] (family : CnLaw.Edition.Family β)
    (readings : List (Interpretation.Reading SourceText)) (names : List (β × String)) : Bool :=
  decide ((names.map Prod.fst).Nodup) && decide ((names.map Prod.snd).Nodup) &&
    names.all (fun pair => !pair.2.isEmpty &&
      readings.any (fun reading => namedProjectionMatches family reading pair.1))

def Versioned.namesByEdition [DecidableEq β] (family : CnLaw.Edition.Family β)
    (readings : List (Interpretation.Reading SourceText)) (names : List (β × String)) : List String :=
  readings.map fun reading =>
    ((names.find? (fun pair => namedProjectionMatches family reading pair.1)).map Prod.snd).getD ""

/-- 各版只写自己的解释及变化参数；一个公共函数负责计算所有版本的实际模型。
参数可为任意类型，包括包含多层条件、分支和共用规则的结构。 -/
def Versioned.ofCases [DecidableEq β] (family : CnLaw.Edition.Family β)
    (evaluate : δ → α) (cases : List (Interpretation.Reading SourceText × δ))
    (registeredUnique :
      (supportedEditions family (cases.map fun (reading, inputs) => ⟨reading, evaluate inputs⟩)).length =
        cases.length := by decide)
    (nonempty : cases.isEmpty = false := by decide)
    (lineage : List ReviewedProvisionChange := [])
    (connectedLineage : ReviewedProvisionChange.lineageConnected
      (cases.map fun (reading, inputs) => ⟨reading, evaluate inputs⟩) lineage = true := by decide)
    (coherentGroup : ReviewedProvisionChange.coherentGroup
      (cases.map fun (reading, inputs) => ⟨reading, evaluate inputs⟩) lineage = true := by decide)
    (projectionNames : List String := [])
    (validProjectionNames : projectionNames.isEmpty = true ∨ projectionNames.length = cases.length := by decide)
    (namedProjections : List (β × String) := [])
    (_validNamedProjections : Versioned.namedProjectionValid family (cases.map Prod.fst) namedProjections = true ∧
      (namedProjections.isEmpty = true ∨ projectionNames.isEmpty = true) := by decide) :
    Versioned β α :=
  { family := family
    rules := cases.map fun (reading, inputs) => ⟨reading, evaluate inputs⟩
    registeredUnique := by simpa only [List.length_map] using registeredUnique
    nonempty := by simpa only [List.isEmpty_map] using nonempty
    lineage := lineage
    connectedLineage := connectedLineage
    coherentGroup := coherentGroup
    projectionNames := if namedProjections.isEmpty then projectionNames
      else Versioned.namesByEdition family (cases.map Prod.fst) namedProjections
    validProjectionNames := by
      split
      · simpa only [List.length_map] using validProjectionNames
      · right
        simp [Versioned.namesByEdition] }

/-- 作者只填写版别构造子、条款定位和原文。家族由整个模型声明给定；
解释函数接收内核构造的法源，不能另行改写主法源。 -/
structure Versioned.EditionCase (family : CnLaw.Edition.Family β) (δ : Type)
    [DecidableEq β] where
  /-- 同文、同规则参数的明确版别集合；不是日期区间或默认向后继承。 -/
  editions : List β
  article : ArticleId
  paragraph : String
  quotation : String
  describe : SourceText → Interpretation.Reading SourceText
  parameters : δ
  nonempty : editions.isEmpty = false
  registered : editions.all (fun edition => (family.reference? edition).isSome) = true

def Versioned.EditionCase.at [DecidableEq β] {family : CnLaw.Edition.Family β}
    (edition : β) (article : ArticleId) (paragraph quotation : String)
    (describe : SourceText → Interpretation.Reading SourceText) (parameters : δ)
    (registered : (family.reference? edition).isSome = true := by decide) :
    Versioned.EditionCase family δ :=
  ⟨[edition], article, paragraph, quotation, describe, parameters, by rfl, by simpa using registered⟩

/-- 只写一次未变的原文、解释和参数。必须明确列出已核对的保留版别；
每版依然生成自己的法源和规则投影，后续核验各版原文。不增加未核对版别，
也不证明实际机构存续或由旧法自动转移权力。 -/
def Versioned.EditionCase.retained [DecidableEq β] {family : CnLaw.Edition.Family β}
    (editions : List β) (article : ArticleId) (paragraph quotation : String)
    (describe : SourceText → Interpretation.Reading SourceText) (parameters : δ)
    (nonempty : editions.isEmpty = false := by decide)
    (registered : editions.all (fun edition => (family.reference? edition).isSome) = true := by decide) :
    Versioned.EditionCase family δ :=
  ⟨editions,article,paragraph,quotation,describe,parameters,nonempty,registered⟩

def Versioned.EditionCase.inputs [DecidableEq β] {family : CnLaw.Edition.Family β}
    (c : Versioned.EditionCase family δ) : List (Interpretation.Reading SourceText × δ) :=
  c.editions.attach.map fun e =>
    let registered := List.all_eq_true.mp c.registered e.val e.property
    let source := SourceText.fromFamily family e.val c.article c.paragraph c.quotation registered
    ({ c.describe source with source := source }, c.parameters)

/-- 只声明一次家族；各版案例在同一模型内直接引用版别。 -/
def Versioned.fromEditions [DecidableEq β] (family : CnLaw.Edition.Family β)
    (evaluate : δ → α) (cases : List (Versioned.EditionCase family δ))
    (lineage : List ReviewedProvisionChange := [])
    (registeredUnique :
      (supportedEditions family ((cases.flatMap Versioned.EditionCase.inputs).map fun (reading, inputs) =>
        ⟨reading, evaluate inputs⟩)).length = (cases.flatMap Versioned.EditionCase.inputs).length := by decide)
    (nonempty : (cases.flatMap Versioned.EditionCase.inputs).isEmpty = false := by decide)
    (connectedLineage : ReviewedProvisionChange.lineageConnected
      ((cases.flatMap Versioned.EditionCase.inputs).map fun (reading, inputs) => ⟨reading, evaluate inputs⟩)
      lineage = true := by decide)
    (coherentGroup : ReviewedProvisionChange.coherentGroup
      ((cases.flatMap Versioned.EditionCase.inputs).map fun (reading, inputs) => ⟨reading, evaluate inputs⟩)
      lineage = true := by decide)
    (projectionNames : List String := [])
    (validProjectionNames : projectionNames.isEmpty = true ∨
      projectionNames.length = (cases.flatMap Versioned.EditionCase.inputs).length := by decide)
    (namedProjections : List (β × String) := [])
    (validNamedProjections : Versioned.namedProjectionValid family
      ((cases.flatMap Versioned.EditionCase.inputs).map Prod.fst) namedProjections = true ∧
      (namedProjections.isEmpty = true ∨ projectionNames.isEmpty = true) := by decide) : Versioned β α :=
  Versioned.ofCases family evaluate (cases.flatMap Versioned.EditionCase.inputs)
    registeredUnique nonempty lineage connectedLineage coherentGroup projectionNames validProjectionNames
    namedProjections validNamedProjections

/-- 供核验自动投影的已登记规则；不生成其他法律判断。 -/
def Versioned.caseAt [DecidableEq β] (v : Versioned β α) (i : Nat)
    (h : i < v.rules.length := by decide) : LegalModel α := v.rules[i]

/-- Native evidence check: compare full pinned source quotations as well as
the typed position proofs. This is checked independently of the model value. -/
def Versioned.exactLineageValid [DecidableEq β] (v : Versioned β α) : Bool :=
  let endpoints := v.lineage.flatMap (fun change => change.before ++ change.after)
  let agrees (source : SourceText) :=
    let candidates := endpoints.filter (fun ep => ep.source.provision == source.provision)
    candidates.isEmpty || candidates.any (fun ep => ep.source == source)
  ReviewedProvisionChange.lineageConnected v.rules v.lineage true &&
    ReviewedProvisionChange.coherentGroup v.rules v.lineage true &&
    v.rules.all (fun model => agrees model.reading.source &&
      model.reading.supporting.all (fun s =>
        if s.role == .relatedProvision && s.source.provision.law == model.provision.law &&
          s.source.provision.edition == model.provision.edition then agrees s.source else true))

/-- Number of automatically exposed case bindings. -/
def Versioned.ruleCount [DecidableEq β] (v : Versioned β α) : Nat := v.rules.length

def Versioned.supported [DecidableEq β] (v : Versioned β α) : List β :=
  supportedEditions v.family v.rules

/-- 汇集同一法律家族中实际绑定的版别；不同问题仍保持独立规则，
并且不接受同名版本构造子对应另一法源的模型。 -/
def Versioned.supportedAcross [DecidableEq β] (family : CnLaw.Edition.Family β)
    (models : List (Versioned β α)) : List β :=
  family.registered.filterMap fun (edition, named) =>
    if models.any (fun m => m.family.reference? edition == some named.reference &&
        (ruleAtEdition? m.family m.rules edition).isSome) then some edition else none

def Versioned.ruleAt? [DecidableEq β] (v : Versioned β α) (edition : β) : Option (LegalModel α) :=
  ruleAtEdition? v.family v.rules edition

def Versioned.expectedAt? [DecidableEq β] (v : Versioned β α) (edition : β) : Option α :=
  expectedAtEdition? v.family v.rules edition

/-- An author who needs the actual evidence or rule selects its registered
edition, rather than relying on its position in the versioned declaration. -/
def Versioned.ruleAt [DecidableEq β] (v : Versioned β α)
    (edition : CnLaw.Edition.Selection v.supported) : LegalModel α :=
  ruleAtSupportedEdition v.family v.rules edition

def Versioned.expectedAt [DecidableEq β] (v : Versioned β α)
    (edition : CnLaw.Edition.Selection v.supported) : α :=
  expectedAtSupportedEdition v.family v.rules edition

/-- 明列模型的原文术语与类型化值精确对应。映射关联实际模型声明（包括版别），
正面表内的每个词组非空、互不重复，且它们的值恰好覆盖模型明列集合。
这不声称原文解释已经获得审定；同义词、未列项和开放列举须另有解释。 -/
structure EnumerationMapping (model : LegalModel (List α)) where
  entries : List (String × List α)
  termsPresent : entries.all (fun e => !(e.1 == "") && !e.2.isEmpty) = true := by decide
  distinctTerms : (entries.map Prod.fst).Nodup := by decide
  distinctValues : (entries.flatMap Prod.snd).Nodup := by decide
  complete : (entries.flatMap Prod.snd).Perm model.expected := by decide

/-- 相同的解释集合可复用映射表；新版引句仍须独立核验词组是否存在。 -/
def EnumerationMapping.rebind {model target : LegalModel (List α)}
    (mapping : EnumerationMapping model) (sameValues : target.expected = model.expected) :
    EnumerationMapping target :=
  { entries := mapping.entries
    termsPresent := mapping.termsPresent
    distinctTerms := mapping.distinctTerms
    distinctValues := mapping.distinctValues
    complete := by simpa only [sameValues] using mapping.complete }

/-- Canonical words must be readable in this exact source quotation, not
invented from a different edition. Explicit supporting paragraphs of that same
law and edition may supply an item. Alternative expressions remain a separate
interpretive question; this is a structural check only. -/
def EnumerationMapping.sourceTermsPresent {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) : Bool :=
  mapping.entries.all (fun e =>
    !e.1.trimAscii.isEmpty &&
      (model.quotation.contains e.1 || model.supporting.any (fun source =>
        decide (source.provision.law = model.provision.law ∧
          source.provision.edition = model.provision.edition) && source.quotation.contains e.1)))

/-- 用于审阅文本覆盖的实际已登记词项，而非对法律文字的自动词性识别。 -/
def EnumerationMapping.terms {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) : List String :=
  mapping.entries.map Prod.fst

/-- 仅解码该版本已声明的明列词组；未知词组不猜测。 -/
def EnumerationMapping.decode {α : Type} {model : LegalModel (List α)} (mapping : EnumerationMapping model) (text : String) : Option (List α) :=
  (mapping.entries.find? (fun e => e.1 == text)).map Prod.snd

/-- 由专题提供经解释确认的明列项语法。开放尾标不是普通枚举项：
它出现则独立映射为残余语义，缺失时不偷偷补回。全部词项必须能解码。
内核不认定任何具体法律词汇，也不推断哪个标记在法律上意味着开放。 -/
structure EnumerationSyntax (α : Type) where
  leading : String
  trailing : String
  separator : String
  residualMarker : String
  residualValue : α

def EnumerationSyntax.decode {α : Type} (form : EnumerationSyntax α)
    (decodeItem : String → Option (List α)) (text : String) : Option (List α) := do
  guard (!form.separator.isEmpty && !form.residualMarker.isEmpty)
  let prefixed ← text.dropPrefix? form.leading
  let body ← prefixed.toString.dropSuffix? form.trailing
  let body := body.toString
  let hasResidual := body.endsWith form.residualMarker
  let explicit := if hasResidual then (body.dropEnd form.residualMarker.length).toString else body
  let items ← (explicit.splitOn form.separator).mapM fun token => do
    let values ← decodeItem token
    guard (!values.isEmpty)
    return values
  return items.flatten ++ if hasResidual then [form.residualValue] else []

/-- 每个实际分句都留下对应的解码结果；未知分句可单独报告。
全量解码不会将未知分句或空结果从原始输入默默过滤掉。 -/
def decodeCoveredClauses {α : Type} (separator : String) (decode : String → Option (List α))
    (text : String) : Option (List α) := do
  guard (!separator.isEmpty)
  let pieces ← (text.splitOn separator).mapM fun clause => do
    let values ← decode clause
    guard (!values.isEmpty)
    return values
  return pieces.flatten

/-- 对照的法律行为类别；不暴露抽取记录的内部结构。 -/
inductive EnumerationRelation where | authority | procedure | composition | duty | permission | prohibition | purpose | right | exemption | other | penalty | effect
  deriving DecidableEq

/-- 类型化枚举可见于行为事项，也可见于被规定的主体/职务。
后者明确保留实际行为语句，不把主体词表塞进事项解码。 -/
inductive EnumerationFocus where
  | statement
  | subject (statement : String)
  deriving DecidableEq

/-- 专题作者只声明所解释的主体、前提、原文语句及类型化解码。
正反语句改写为可审查的例子，不直接操作 Norm。 -/
structure EnumerationProjection (model : LegalModel (List α)) where
  relation : EnumerationRelation
  /-- 单一记录默认沿用该关系；只有多记录组成才需明确登记完整关系列表。 -/
  paragraphRelations : List EnumerationRelation := [relation]
  actor : String := ""
  focus : EnumerationFocus := .statement
  prerequisites : List String := []
  exceptions : List String := []
  /-- 本专题已核实的法律地域范围及时间／程序状态限定。无声明时不接受
  抽取中出现的额外结构字段；声明时精确核验，不将地域词猜作权力范围。 -/
  territorialScope : Option String := none
  proceduralTiming : Option String := none
  /-- 已核实数量、单位或期间比较的原文表达。实际数值/比较含义仍由
  类型化模型和解码给出，不从此字符串单独推出法律计算。 -/
  quantityConstraint : Option String := none
  decode : String → Option (List α)
  variants : List ((String → String) × Option Bool) := []
  wrongActors : List String := []
  wrongStatements : List String := []
  /-- 只用于列举的统领句：明确声明主体后面表示各项共同法律行为类别的原文字样。
  实际抽取若仅记录子项，核验还须逐项确认其主体与行为类别，不能由此
  核验任何子项的事项或条件。含额外条件的统领句不用此入口。 -/
  introductionSuffix : Option String := none
  /-- 固定原文中的印刷换行在抽取记录中被连接时，显式选择这一格式表示。
  不删除空格、标点或文字；模型仍保存固定原文的完整换行。 -/
  joinPrintedLines : Bool := false
  /-- 已核印刷标点在两个抽取记录之间未保留时，明确登记原文分隔符。
  核验器只允许标点，不得借此补入任何实质文字。 -/
  recordSeparators : List String := []
  /-- 检验从期望模型删除实际已解码项时是否产生分歧；适用于完全覆盖投影。 -/
  auditModelOmissions : Bool := false

-- 单记录默认值和旧显式写法定义等价；多记录不得折叠为单记录。
example (model : LegalModel (List α)) (decode : String → Option (List α)) :
    ({ relation := .procedure, paragraphRelations := [.procedure], prerequisites := [], decode := decode } :
      EnumerationProjection model) =
      { relation := .procedure, prerequisites := [], decode := decode } := rfl

example (model : LegalModel (List α)) (decode : String → Option (List α)) :
    ({ relation := .penalty, prerequisites := [], decode := decode } :
      EnumerationProjection model) =
      { relation := .penalty, decode := decode } := rfl

example (model : LegalModel (List α)) (decode : String → Option (List α)) :
    ({ relation := .procedure, paragraphRelations := [.procedure,.duty],
       prerequisites := [], decode := decode } : EnumerationProjection model).paragraphRelations =
      [.procedure,.duty] := rfl

/-- 正文版别见证使用已核对的条号标题（包含原文分隔空格）。 -/
structure HistoricalQuotation where
  source : SourceText
  heading : String

/-- 独立历史正文的核验请求来自实际法律模型的原文；不创建旧版 Norm。
可直接从版本化模型各规则及其辅助法源派生，不重复填写引文或条号。 -/
structure HistoricalQuotationProjection where
  sources : List SourceText

def HistoricalQuotationProjection.ofModels (rules : List (LegalModel α)) : HistoricalQuotationProjection :=
  ⟨(rules.flatMap (fun model => model.reading.source :: model.supporting)).eraseDups⟩

def HistoricalQuotationProjection.witnessAt (projection : HistoricalQuotationProjection) (index : Nat)
    (heading : String) (valid : index < projection.sources.length := by decide) : HistoricalQuotation :=
  ⟨projection.sources[index], heading⟩

/-- 安全读取已登记的历史引句；未知索引显式返回 none，
不要求调用方对大型模型的列表长度另做递归归约证明。 -/
def HistoricalQuotationProjection.witnessAt? (projection : HistoricalQuotationProjection)
    (index : Nat) (heading : String) : Option HistoricalQuotation := do
  return ⟨← projection.sources[index]?, heading⟩

end LegalModel
end CnLaw

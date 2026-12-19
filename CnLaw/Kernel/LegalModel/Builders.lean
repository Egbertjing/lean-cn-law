import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.OrganizationIdentity

/-!
# CnLaw.Kernel.LegalModel.Builders — 零信任削弱的法源模型与对照组合子

本模块为 `LegalModel`、`Interpretation.Reading`、`EnumerationMapping`、`EnumerationProjection`
与 `Organization` 名称/引用声明提供纯内核、默认失败关闭（fail-closed）的精简构造器与解码组合子：

1. **零宏生成声明、100% 保持显式顶层定义**：所有 `@[legal_model]` 与 `@[norm_projection]`
   仍由作者显式书写 `def`，完整保留 `CnLawNormVerify.Conformance` 基于源码标识符区间的归属审计。
2. **WHNF 直达内核构造子**：所有 `LegalModel` 构造器在 `Meta.whnf` 下一步规约为 `LegalModel.mk`，
   确保 `CnLawNormVerify.Discovery` 的 `expectedReferences` 与 `Conformance` 的 `listConstructorValues`
   与手写结构字面量完全等价；不包装 `LegalModel.validity` 或 `LegalModel.provisionChange`。
3. **规避长中文引文与排列搜索的内核归约瓶颈**：单分句映射 `EnumerationMapping.single`
   以 `List.Pairwise` 与 `List.Perm.refl` 直接给出 O(1) 唯一性与完备性证明，
   多分句/逐项映射优先走定义等价的 `List.Perm.refl` 快路径并在重排场景回退至 `decide`，
   无需放宽 `maxRecDepth` 或牺牲任何编译期核验条件。
4. **失败关闭解码组合子**：所有前缀/后缀包裹、剥离、分句切分、精确匹配与顺序链式解码
   对空文本、缺失词缀、分句数量不符或任一子项未命中词表一律返回 `none`。
-/

namespace CnLaw.Interpretation

/-- 同法或跨条款的关联条文支撑依据。`scopeNote` 仍须非空并由 `Reading.described` 独立核验。 -/
def InterpretiveSupport.related {Source : Type} (source : Source) (scopeNote : String) :
    InterpretiveSupport Source :=
  ⟨source, .relatedProvision, scopeNote⟩

/-- 配套法规、实施条例或部门规范支撑依据。 -/
def InterpretiveSupport.companion {Source : Type} (source : Source) (scopeNote : String) :
    InterpretiveSupport Source :=
  ⟨source, .companionNorm, scopeNote⟩

/-- 有权法律解释或司法解释支撑依据。 -/
def InterpretiveSupport.authoritative {Source : Type} (source : Source) (scopeNote : String) :
    InterpretiveSupport Source :=
  ⟨source, .authoritativeInterpretation, scopeNote⟩

/-- 历史正文或修正沿革对照依据。 -/
def InterpretiveSupport.historical {Source : Type} (source : Source) (scopeNote : String) :
    InterpretiveSupport Source :=
  ⟨source, .historicalText, scopeNote⟩

/-- 文义解释溯源记录。强制保留显式 `conclusion` 与 `scopeNote`，绝不填充空占位说明。 -/
def Reading.literal {Source : Type} (source : Source) (conclusion scopeNote : String)
    (supporting : List (InterpretiveSupport Source) := [])
    (assumptions : List String := [])
    (externalFacts : List String := []) : Reading Source :=
  { source := source
    methods := [.literal]
    conclusion := conclusion
    scopeNote := scopeNote
    supporting := supporting
    assumptions := assumptions
    externalFacts := externalFacts }

/-- 基于既有解释模板切换到同专题另一条款主法源；默认清空 `supporting` 以防跨款误继承。 -/
def Reading.atSource {Source : Type} (reading : Reading Source) (source : Source)
    (conclusion : String := reading.conclusion)
    (scopeNote : String := reading.scopeNote)
    (supporting : List (InterpretiveSupport Source) := []) : Reading Source :=
  { reading with
    source := source
    conclusion := conclusion
    scopeNote := scopeNote
    supporting := supporting }

/-- 向既有解释追加一组 `.relatedProvision` 辅助法源（常用于共享动作词汇适配器汇集各分句法源）。 -/
def Reading.withRelated {Source : Type} (reading : Reading Source)
    (extra : List (Source × String)) : Reading Source :=
  { reading with
    supporting := reading.supporting ++ extra.map fun (src, note) => ⟨src, .relatedProvision, note⟩ }

end CnLaw.Interpretation

namespace CnLaw.LegalModel
open CnLaw.LawSource CnLaw.Interpretation

private theorem singleton_nodup {α : Type} (x : α) : ([x] : List α).Nodup :=
  List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil

private theorem flatMap_singleton_snd {α β : Type} (atoms : List (α × β)) :
    (atoms.map fun (t, v) => (t, [v])).flatMap Prod.snd = atoms.map Prod.snd := by
  induction atoms with
  | nil => rfl
  | cons _ tl ih => simp [ih]

/-- 直接由法源、结论、适用边界与模型值构造 `LegalModel`（默认采用 `[.literal]` 解释方法）。
在 `Meta.whnf` 下一步规约为 `LegalModel.mk`，不引入任何额外判断依赖。 -/
def literal {α : Type} (source : SourceText) (conclusion scopeNote : String) (expected : α)
    (methods : List Method := [.literal])
    (supporting : List (InterpretiveSupport SourceText) := [])
    (assumptions : List String := [])
    (externalFacts : List String := []) : LegalModel α :=
  ⟨{ source := source
     methods := methods
     conclusion := conclusion
     scopeNote := scopeNote
     supporting := supporting
     assumptions := assumptions
     externalFacts := externalFacts }, expected⟩

/-- 复用同一条款的既有解释说明，绑定该条款的另一类型化切面或明列范围。 -/
def withExpected {α β : Type} (base : LegalModel α) (expected : β)
    (conclusion : String := base.reading.conclusion)
    (scopeNote : String := base.reading.scopeNote) : LegalModel β :=
  ⟨{ base.reading with conclusion := conclusion, scopeNote := scopeNote }, expected⟩

/-- 沿用既有模型的解释方法、假设与外部事实说明，切换到新主法源并绑定模型值（默认清空 `supporting`）。 -/
def atSource {α β : Type} (base : LegalModel α) (source : SourceText) (expected : β)
    (conclusion : String := base.reading.conclusion)
    (scopeNote : String := base.reading.scopeNote)
    (supporting : List (InterpretiveSupport SourceText) := []) : LegalModel β :=
  ⟨base.reading.atSource source conclusion scopeNote supporting, expected⟩

/-- 追加一组关联条文法源并绑定新的模型值（例如为 `@[legal_action]` 共享动作适配器汇总子句法源）。 -/
def withRelatedSources {α β : Type} (base : LegalModel α)
    (extra : List (SourceText × String)) (expected : β)
    (conclusion : String := base.reading.conclusion)
    (scopeNote : String := base.reading.scopeNote) : LegalModel β :=
  ⟨{ (base.reading.withRelated extra) with conclusion := conclusion, scopeNote := scopeNote }, expected⟩

/-- 提取已绑定模型的主法源作为 `.relatedProvision` 辅助法源条目。 -/
def asRelatedSupport {α : Type} (model : LegalModel α) (scopeNote : String) :
    InterpretiveSupport SourceText :=
  ⟨model.reading.source, .relatedProvision, scopeNote⟩

/-- 提取已绑定模型的主法源作为 `.historicalText` 历史对照条目。 -/
def asHistoricalSupport {α : Type} (model : LegalModel α) (scopeNote : String) :
    InterpretiveSupport SourceText :=
  ⟨model.reading.source, .historicalText, scopeNote⟩

/-- 由「原文词项 × 类型化值列表」表直接构造明列范围模型，避免将同一值列表在模型与映射中手写两遍。
仅用于纯范围切片；若模型值须与独立规则函数的过滤结果交叉核对，请保留模型侧的规则计算并用 `mapEntries` 对照。 -/
def ofEntries {α : Type} (reading : Reading SourceText)
    (entries : List (String × List α)) : LegalModel (List α) :=
  ⟨reading, entries.flatMap Prod.snd⟩

/-- 由一对一「原文词项 × 单一类型化值」表直接构造明列范围模型。 -/
def ofAtoms {α : Type} (reading : Reading SourceText)
    (atoms : List (String × α)) : LegalModel (List α) :=
  ⟨reading, atoms.map Prod.snd⟩

/-! ## `EnumerationMapping` 精简构造器 -/

/-- 单词项明列映射：将单个原文词组映射到 `model.expected` 全体元素。
以 `singleton_nodup` 与 `List.Perm.refl` 在 O(1) 内完成词项无重复与完备性证明，
彻底避免长中文引文及多元素 `List.Perm` 在 `decide` 下的内核递归爆炸。 -/
def EnumerationMapping.single {α : Type} [DecidableEq α]
    (model : LegalModel (List α)) (term : String)
    (termNonempty : term ≠ "" := by first | simp | decide)
    (valuesNonempty : model.expected ≠ [] := by first | decide | simp)
    (distinctValues : model.expected.Nodup := by first | exact singleton_nodup _ | decide | simp) :
    EnumerationMapping model where
  entries := [(term, model.expected)]
  termsPresent := by simp [termNonempty, valuesNonempty]
  distinctTerms := singleton_nodup term
  distinctValues := by simpa using distinctValues
  complete := by simp

/-- 单词项显式核对映射：当 `model.expected` 由独立规则函数过滤计算得出时，
显式传入预期列表 `values` 以强制编译期核验 `values.Perm model.expected`，同时保持长词项 O(1) 唯一性证明。 -/
def EnumerationMapping.singleExplicit {α : Type} [DecidableEq α]
    (model : LegalModel (List α)) (term : String) (values : List α)
    (termNonempty : term ≠ "" := by first | simp | decide)
    (valuesNonempty : values ≠ [] := by first | decide | simp)
    (distinctValues : values.Nodup := by first | exact singleton_nodup _ | decide | simp)
    (complete : values.Perm model.expected := by
      first | exact List.Perm.refl _ | simpa using List.Perm.refl model.expected | decide) :
    EnumerationMapping model where
  entries := [(term, values)]
  termsPresent := by simp [termNonempty, valuesNonempty]
  distinctTerms := singleton_nodup term
  distinctValues := by simpa using distinctValues
  complete := by simpa using complete

/-- 多词项明列映射：当展开顺序与 `model.expected` 定义等价（包括 `LegalModel.ofEntries`）时
走 O(1) `List.Perm.refl` 快路径，顺序重排时自动回退至 `decide`；长中文词项自动优先走 `simp`。 -/
def EnumerationMapping.ofEntries {α : Type} [DecidableEq α]
    {model : LegalModel (List α)} (entries : List (String × List α))
    (termsPresent : entries.all (fun e => !(e.1 == "") && !e.2.isEmpty) = true := by
      first | simp | decide)
    (distinctTerms : (entries.map Prod.fst).Nodup := by
      first | simp | decide)
    (distinctValues : (entries.flatMap Prod.snd).Nodup := by
      first | decide | simp)
    (complete : (entries.flatMap Prod.snd).Perm model.expected := by
      first | exact List.Perm.refl _ | simpa using List.Perm.refl model.expected | decide) :
    EnumerationMapping model where
  entries := entries
  termsPresent := termsPresent
  distinctTerms := distinctTerms
  distinctValues := distinctValues
  complete := complete

/-- 一对一原子词项映射：作者直接书写 `[("词项", .ctor), ...]`，无需为每一项包裹单元素列表 `[.ctor]`。 -/
def EnumerationMapping.ofAtoms {α : Type} [DecidableEq α]
    {model : LegalModel (List α)} (atoms : List (String × α))
    (termsPresent : (atoms.map fun (t, v) => (t, [v])).all (fun e => !(e.1 == "") && !e.2.isEmpty) = true := by
      first | simp | decide)
    (distinctTerms : ((atoms.map fun (t, v) => (t, [v])).map Prod.fst).Nodup := by
      first | simp | decide)
    (distinctValues : (atoms.map Prod.snd).Nodup := by
      first | decide | simp)
    (complete : (atoms.map Prod.snd).Perm model.expected := by
      first | exact List.Perm.refl _ | simpa using List.Perm.refl model.expected | decide) :
    EnumerationMapping model where
  entries := atoms.map fun (t, v) => (t, [v])
  termsPresent := termsPresent
  distinctTerms := distinctTerms
  distinctValues := by simpa only [flatMap_singleton_snd] using distinctValues
  complete := by simpa only [flatMap_singleton_snd] using complete

/-- 点号调用入口：`model.mapSingle "原文词项"`，直接推导出具名目标类型 `EnumerationMapping model`。 -/
def mapSingle {α : Type} [DecidableEq α] (model : LegalModel (List α)) (term : String)
    (termNonempty : term ≠ "" := by first | simp | decide)
    (valuesNonempty : model.expected ≠ [] := by first | decide | simp)
    (distinctValues : model.expected.Nodup := by first | exact singleton_nodup _ | decide | simp) :
    EnumerationMapping model :=
  EnumerationMapping.single model term termNonempty valuesNonempty distinctValues

/-- 点号调用入口：`model.mapSingleExplicit "原文词项" [.a, .b]`。 -/
def mapSingleExplicit {α : Type} [DecidableEq α] (model : LegalModel (List α))
    (term : String) (values : List α)
    (termNonempty : term ≠ "" := by first | simp | decide)
    (valuesNonempty : values ≠ [] := by first | decide | simp)
    (distinctValues : values.Nodup := by first | exact singleton_nodup _ | decide | simp)
    (complete : values.Perm model.expected := by
      first | exact List.Perm.refl _ | simpa using List.Perm.refl model.expected | decide) :
    EnumerationMapping model :=
  EnumerationMapping.singleExplicit model term values termNonempty valuesNonempty distinctValues complete

/-- 点号调用入口：`model.mapEntries [("词项", [.a]), ...]`，无需重复书写 `: EnumerationMapping model`。 -/
def mapEntries {α : Type} [DecidableEq α] (model : LegalModel (List α))
    (entries : List (String × List α))
    (termsPresent : entries.all (fun e => !(e.1 == "") && !e.2.isEmpty) = true := by
      first | simp | decide)
    (distinctTerms : (entries.map Prod.fst).Nodup := by
      first | simp | decide)
    (distinctValues : (entries.flatMap Prod.snd).Nodup := by
      first | decide | simp)
    (complete : (entries.flatMap Prod.snd).Perm model.expected := by
      first | exact List.Perm.refl _ | simpa using List.Perm.refl model.expected | decide) :
    EnumerationMapping model :=
  EnumerationMapping.ofEntries (model := model) entries termsPresent distinctTerms distinctValues complete

/-- 点号调用入口：`model.mapAtoms [("词项", .a), ...]`，无需重复书写 `: EnumerationMapping model`。 -/
def mapAtoms {α : Type} [DecidableEq α] (model : LegalModel (List α))
    (atoms : List (String × α))
    (termsPresent : (atoms.map fun (t, v) => (t, [v])).all (fun e => !(e.1 == "") && !e.2.isEmpty) = true := by
      first | simp | decide)
    (distinctTerms : ((atoms.map fun (t, v) => (t, [v])).map Prod.fst).Nodup := by
      first | simp | decide)
    (distinctValues : (atoms.map Prod.snd).Nodup := by
      first | decide | simp)
    (complete : (atoms.map Prod.snd).Perm model.expected := by
      first | exact List.Perm.refl _ | simpa using List.Perm.refl model.expected | decide) :
    EnumerationMapping model :=
  EnumerationMapping.ofAtoms (model := model) atoms termsPresent distinctTerms distinctValues complete

/-! ## 失败关闭（Fail-Closed）解码组合子 -/

/-- 为抽取的主体或行为短语补回原文固定前/后缀后按词表精确解码；空输入直接拒绝。 -/
def EnumerationMapping.decodeWrapped {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (pre : String := "") (suf : String := "")
    (text : String) : Option (List α) := do
  guard (!text.isEmpty)
  mapping.decode (pre ++ text ++ suf)

/-- 剥离抽取记录中的固定引导前缀与后缀，可选补回规范词缀后按词表精确解码；词缀缺失或核心为空均返回 `none`。 -/
def EnumerationMapping.decodeStripped {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model)
    (dropPre : String := "") (dropSuf : String := "")
    (rePre : String := "") (reSuf : String := "")
    (text : String) : Option (List α) := do
  let afterPre ← text.dropPrefix? dropPre
  let core ← afterPre.toString.dropSuffix? dropSuf
  let coreStr := core.toString
  guard (!coreStr.isEmpty)
  mapping.decode (rePre ++ coreStr ++ reSuf)

/-- 可选补回固定前/后缀后按分隔符全量切分并逐项解码；任一分句未知或分隔符为空均整体返回 `none`。 -/
def EnumerationMapping.decodeSplit {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (sep : String)
    (pre : String := "") (suf : String := "")
    (text : String) : Option (List α) := do
  guard (!text.isEmpty)
  decodeCoveredClauses sep mapping.decode (pre ++ text ++ suf)

/-- 先剥离外层固定前/后缀（如「由……组成」），可选补回词缀后再按分隔符全量切分解码。 -/
def EnumerationMapping.decodeStrippedSplit {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (sep : String)
    (dropPre : String := "") (dropSuf : String := "")
    (rePre : String := "") (reSuf : String := "")
    (text : String) : Option (List α) := do
  let afterPre ← text.dropPrefix? dropPre
  let core ← afterPre.toString.dropSuffix? dropSuf
  let coreStr := core.toString
  guard (!coreStr.isEmpty)
  decodeCoveredClauses sep mapping.decode (rePre ++ coreStr ++ reSuf)

/-- 精确核对抽取字段等于 `expectedText` 后，解码原文中的对应条件或术语 `canonicalTerm`。 -/
def EnumerationMapping.decodeExact {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (expectedText canonicalTerm : String)
    (text : String) : Option (List α) := do
  guard (!expectedText.isEmpty && !canonicalTerm.isEmpty && text == expectedText)
  mapping.decode canonicalTerm

/-- 按分隔符切分为固定段数，并为每一段分别附加显式前/后缀后逐段解码；段数不符或任一段为空立即失败。 -/
def EnumerationMapping.decodeWrappedParts {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (sep : String) (wrappers : List (String × String))
    (text : String) : Option (List α) := do
  guard (!sep.isEmpty && !wrappers.isEmpty)
  let parts := text.splitOn sep
  guard (parts.length == wrappers.length)
  let decoded ← (wrappers.zip parts).mapM fun ((pre, suf), part) => do
    guard (!part.isEmpty)
    let values ← mapping.decode (pre ++ part ++ suf)
    guard (!values.isEmpty)
    return values
  return decoded.flatten

/-- 按分隔符切分为与 `prefixes` 等长的各段，为每段补回对应前缀后逐段解码。 -/
def EnumerationMapping.decodeParts {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (sep : String) (prefixes : List String)
    (text : String) : Option (List α) :=
  mapping.decodeWrappedParts sep (prefixes.map fun pre => (pre, "")) text

/-- 按分隔符切分首段与后续并列分句：首段补回主体/前提词缀解码，后续每一分句直接按词表全量解码。 -/
def EnumerationMapping.decodeHeadTail {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (sep : String)
    (headPrefix : String) (headSuffix : String := "")
    (text : String) : Option (List α) := do
  guard (!sep.isEmpty && !text.isEmpty)
  let first :: rest := text.splitOn sep | none
  guard (!first.isEmpty)
  let headValues ← mapping.decode (headPrefix ++ first ++ headSuffix)
  guard (!headValues.isEmpty)
  let tailValues ← rest.mapM fun clause => do
    guard (!clause.isEmpty)
    let values ← mapping.decode clause
    guard (!values.isEmpty)
    return values
  return headValues ++ tailValues.flatten

private def decodeChainLoop {α : Type} (decode : String → Option (List α)) :
    List String → String → Option (List α)
  | [], remaining => do
    guard (!remaining.isEmpty)
    let tailValues ← decode remaining
    guard (!tailValues.isEmpty)
    return tailValues
  | term :: rest, remaining => do
    guard (!term.isEmpty)
    let after ← remaining.dropPrefix? term
    let headValues ← decode term
    guard (!headValues.isEmpty)
    let restValues ← decodeChainLoop decode rest after.toString
    return headValues ++ restValues

/-- 按顺序依次剥离并解码无分隔符串联的前置定语/阶段词项 `leadingTerms`，最后解码非空尾部词项。 -/
def EnumerationMapping.decodeChain {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (leadingTerms : List String)
    (text : String) : Option (List α) := do
  guard (!leadingTerms.isEmpty)
  decodeChainLoop mapping.decode leadingTerms text

/-- 使用显式开放列举语法 `EnumerationSyntax` 解码词表项与残余标记。 -/
def EnumerationMapping.decodeSyntax {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (form : EnumerationSyntax α)
    (text : String) : Option (List α) :=
  form.decode mapping.decode text

/-! ## `EnumerationProjection` 精简构造器 -/

/-- 行为事项焦点（`.statement`）对照投影构造器：`prerequisites` 默认为空列表，`auditModelOmissions` 默认开启。 -/
def EnumerationProjection.statement {α : Type} {model : LegalModel (List α)}
    (relation : EnumerationRelation) (actor : String)
    (decode : String → Option (List α))
    (prerequisites : List String := [])
    (exceptions : List String := [])
    (paragraphRelations : List EnumerationRelation := [relation])
    (territorialScope : Option String := none)
    (proceduralTiming : Option String := none)
    (quantityConstraint : Option String := none)
    (variants : List ((String → String) × Option Bool) := [])
    (wrongActors : List String := [])
    (wrongStatements : List String := [])
    (joinPrintedLines : Bool := false)
    (recordSeparators : List String := [])
    (auditModelOmissions : Bool := true) : EnumerationProjection model :=
  { relation := relation
    paragraphRelations := paragraphRelations
    actor := actor
    focus := .statement
    prerequisites := prerequisites
    exceptions := exceptions
    territorialScope := territorialScope
    proceduralTiming := proceduralTiming
    quantityConstraint := quantityConstraint
    decode := decode
    variants := variants
    wrongActors := wrongActors
    wrongStatements := wrongStatements
    joinPrintedLines := joinPrintedLines
    recordSeparators := recordSeparators
    auditModelOmissions := auditModelOmissions }

/-- 主体/职务焦点（`.subject statementText`）对照投影构造器：`prerequisites` 默认为空列表，`auditModelOmissions` 默认开启。 -/
def EnumerationProjection.subject {α : Type} {model : LegalModel (List α)}
    (relation : EnumerationRelation) (statementText : String)
    (decode : String → Option (List α))
    (prerequisites : List String := [])
    (exceptions : List String := [])
    (paragraphRelations : List EnumerationRelation := [relation])
    (territorialScope : Option String := none)
    (proceduralTiming : Option String := none)
    (quantityConstraint : Option String := none)
    (variants : List ((String → String) × Option Bool) := [])
    (wrongActors : List String := [])
    (wrongStatements : List String := [])
    (joinPrintedLines : Bool := false)
    (recordSeparators : List String := [])
    (auditModelOmissions : Bool := true) : EnumerationProjection model :=
  { relation := relation
    paragraphRelations := paragraphRelations
    actor := ""
    focus := .subject statementText
    prerequisites := prerequisites
    exceptions := exceptions
    territorialScope := territorialScope
    proceduralTiming := proceduralTiming
    quantityConstraint := quantityConstraint
    decode := decode
    variants := variants
    wrongActors := wrongActors
    wrongStatements := wrongStatements
    joinPrintedLines := joinPrintedLines
    recordSeparators := recordSeparators
    auditModelOmissions := auditModelOmissions }

/-- 编号列举统领句（`introductionSuffix`）对照投影构造器。 -/
def EnumerationProjection.intro {α : Type} {model : LegalModel (List α)}
    (relation : EnumerationRelation) (actor suffix : String)
    (decode : String → Option (List α))
    (auditModelOmissions : Bool := true) : EnumerationProjection model :=
  { relation := relation
    paragraphRelations := [relation]
    actor := actor
    focus := .statement
    prerequisites := []
    introductionSuffix := some suffix
    decode := decode
    auditModelOmissions := auditModelOmissions }

/-- 从既有 `mapping : EnumerationMapping model` 直接构造 `.statement` 投影：
自动绑定同一具名 `model`，默认使用 `mapping.decode` 并开启 `auditModelOmissions`。 -/
def EnumerationMapping.statement {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model)
    (relation : EnumerationRelation) (actor : String)
    (decode : String → Option (List α) := mapping.decode)
    (prerequisites : List String := [])
    (exceptions : List String := [])
    (paragraphRelations : List EnumerationRelation := [relation])
    (territorialScope : Option String := none)
    (proceduralTiming : Option String := none)
    (quantityConstraint : Option String := none)
    (variants : List ((String → String) × Option Bool) := [])
    (wrongActors : List String := [])
    (wrongStatements : List String := [])
    (joinPrintedLines : Bool := false)
    (recordSeparators : List String := [])
    (auditModelOmissions : Bool := true) : EnumerationProjection model :=
  EnumerationProjection.statement (model := model) relation actor decode
    prerequisites exceptions paragraphRelations territorialScope proceduralTiming quantityConstraint
    variants wrongActors wrongStatements joinPrintedLines recordSeparators auditModelOmissions

/-- 从既有 `mapping : EnumerationMapping model` 直接构造 `.subject` 投影：
自动绑定同一具名 `model`，默认使用 `mapping.decode` 并开启 `auditModelOmissions`。 -/
def EnumerationMapping.subject {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model)
    (relation : EnumerationRelation) (statementText : String)
    (decode : String → Option (List α) := mapping.decode)
    (prerequisites : List String := [])
    (exceptions : List String := [])
    (paragraphRelations : List EnumerationRelation := [relation])
    (territorialScope : Option String := none)
    (proceduralTiming : Option String := none)
    (quantityConstraint : Option String := none)
    (variants : List ((String → String) × Option Bool) := [])
    (wrongActors : List String := [])
    (wrongStatements : List String := [])
    (joinPrintedLines : Bool := false)
    (recordSeparators : List String := [])
    (auditModelOmissions : Bool := true) : EnumerationProjection model :=
  EnumerationProjection.subject (model := model) relation statementText decode
    prerequisites exceptions paragraphRelations territorialScope proceduralTiming quantityConstraint
    variants wrongActors wrongStatements joinPrintedLines recordSeparators auditModelOmissions

/-- 从既有 `mapping : EnumerationMapping model` 直接构造列举统领句投影。 -/
def EnumerationMapping.intro {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model)
    (relation : EnumerationRelation) (actor suffix : String)
    (decode : String → Option (List α) := mapping.decode)
    (auditModelOmissions : Bool := true) : EnumerationProjection model :=
  EnumerationProjection.intro (model := model) relation actor suffix decode auditModelOmissions

end CnLaw.LegalModel

namespace CnLaw.LawSource

/-- 从已有 `SourceText` 直接构造文义解释绑定的 `LegalModel`。 -/
def SourceText.literalModel {α : Type} (source : SourceText)
    (conclusion scopeNote : String) (expected : α)
    (methods : List CnLaw.Interpretation.Method := [.literal])
    (supporting : List (CnLaw.Interpretation.InterpretiveSupport SourceText) := [])
    (assumptions : List String := [])
    (externalFacts : List String := []) : CnLaw.LegalModel α :=
  CnLaw.LegalModel.literal source conclusion scopeNote expected
    methods supporting assumptions externalFacts

end CnLaw.LawSource

namespace CnLaw.Edition

/-- 从集中登记的 `Edition.Family` 一步构造带完整文义解释的 `LegalModel`（无需另设中间 `Reading` 定义）。 -/
def Family.literalModel {β α : Type} [DecidableEq β] (family : Family β)
    (version : β) (article : ArticleId) (paragraph quotation conclusion scopeNote : String)
    (expected : α)
    (methods : List CnLaw.Interpretation.Method := [.literal])
    (supporting : List (CnLaw.Interpretation.InterpretiveSupport CnLaw.LawSource.SourceText) := [])
    (assumptions : List String := [])
    (externalFacts : List String := [])
    (registered : (family.reference? version).isSome = true := by decide) :
    CnLaw.LegalModel α :=
  CnLaw.LegalModel.literal (family.source version article paragraph quotation registered)
    conclusion scopeNote expected methods supporting assumptions externalFacts

end CnLaw.Edition

namespace CnLaw.Organization

/-- 单一正式机关/类别名称映射：O(1) 无重复证明，消除连续三个 `by decide` 样板。 -/
def IdentityNames.single {α : Type} (model : CnLaw.LegalModel α) (name : String)
    (sourceSubject : Bool := false)
    (composedNames : List (String × List String) := [])
    (termNonempty : name ≠ "" := by first | simp | decide) :
    IdentityNames model where
  names := [name]
  nonempty := rfl
  distinct := List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  termsPresent := by simp [termNonempty]
  sourceSubject := sourceSubject
  composedNames := composedNames

/-- 多名称（正式名与法定别称）映射构造器，自动完成非空与互异证明。 -/
def IdentityNames.ofList {α : Type} (model : CnLaw.LegalModel α) (names : List String)
    (sourceSubject : Bool := false)
    (composedNames : List (String × List String) := [])
    (nonempty : !names.isEmpty = true := by decide)
    (distinct : names.Nodup := by first | simp | decide)
    (termsPresent : names.all (fun name => !(name == "")) = true := by first | simp | decide) :
    IdentityNames model where
  names := names
  nonempty := nonempty
  distinct := distinct
  termsPresent := termsPresent
  sourceSubject := sourceSubject
  composedNames := composedNames

/-- 明列映射全部元素统一指向同一具体机关身份 `OrgId`。 -/
def OrganizationReferences.uniformOrg {α : Type} {model : CnLaw.LegalModel (List α)}
    (mapping : CnLaw.LegalModel.EnumerationMapping model) (org : OrgId) :
    OrganizationReferences mapping :=
  ⟨fun _ => some (.organization org)⟩

/-- 明列映射全部元素统一指向同一法定机关类别 `OrgType`。 -/
def OrganizationReferences.uniformType {α : Type} {model : CnLaw.LegalModel (List α)}
    (mapping : CnLaw.LegalModel.EnumerationMapping model) (orgType : OrgType) :
    OrganizationReferences mapping :=
  ⟨fun _ => some (.organizationType orgType)⟩

end CnLaw.Organization

namespace CnLaw.LegalModel

/-- 点号调用入口：`mapping.uniformOrgId orgId`。 -/
def EnumerationMapping.uniformOrgId {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (org : CnLaw.Organization.OrgId) :
    CnLaw.Organization.OrganizationReferences mapping :=
  CnLaw.Organization.OrganizationReferences.uniformOrg mapping org

/-- 点号调用入口：`mapping.uniformOrgType orgType`。 -/
def EnumerationMapping.uniformOrgType {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (orgType : CnLaw.Organization.OrgType) :
    CnLaw.Organization.OrganizationReferences mapping :=
  CnLaw.Organization.OrganizationReferences.uniformType mapping orgType

/-- 点号调用入口：`mapping.orgRefs referentFn`。 -/
def EnumerationMapping.orgRefs {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (referent : α → Option CnLaw.Organization.OrgRef) :
    CnLaw.Organization.OrganizationReferences mapping :=
  ⟨referent⟩

/-! ## 内置失败关闭与长引文编译期自检 -/
section SelfTests

private def sampleSource : CnLaw.LawSource.SourceText :=
  ⟨⟨.pending "builders_self_test" "测试规范", "2026-01-01", .ordinary 1, "1"⟩,
   "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。"⟩

private def longSingleModel : LegalModel (List Nat) :=
  sampleSource.literalModel "长引文单词项测试" "仅自检" [1, 2, 3, 4, 5, 6]

-- 验证超过 60 个汉字的长词项与 6 元素列表在 O(1) 内通过，无需手动 `termsPresent := by simp`
private def longSingleMap : EnumerationMapping longSingleModel :=
  longSingleModel.mapSingle "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告"

private def multiEntryReading :=
  CnLaw.Interpretation.Reading.literal sampleSource "多词项测试" "仅自检"
    (supporting := [.related sampleSource "同条关联自检"])

private def multiEntryModel : LegalModel (List Nat) :=
  LegalModel.ofEntries multiEntryReading [("甲", [1, 2]), ("乙", [3]), ("丙", [4])]

private def multiEntryMap : EnumerationMapping multiEntryModel :=
  multiEntryModel.mapEntries [("甲", [1, 2]), ("乙", [3]), ("丙", [4])]

private def permutedModel : LegalModel (List Nat) :=
  multiEntryModel.withExpected [3, 1, 2]

private def permutedAtomsMap : EnumerationMapping permutedModel :=
  permutedModel.mapAtoms [("一", 1), ("二", 2), ("三", 3)]

-- `atSource` 默认清空旧 `supporting`，防止跨款误继承辅助法源
example : (multiEntryModel.atSource sampleSource [1]).reading.supporting.isEmpty = true := rfl

-- 超长引文词项映射、多词项乱序置换映射与投影默认参数纯内核定义等价及空输入失败关闭自检
-- （依赖 `String.Slice` / `String.splitOn` 的运行时切片解码组合子完整正反例由 `CnLawNormVerify` 与回归测试编译期 `#guard` 核验）
example :
    longSingleMap.entries =
      [("县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告",
        [1, 2, 3, 4, 5, 6])] := rfl
example : permutedAtomsMap.entries = [("一", [1]), ("二", [2]), ("三", [3])] := rfl
example : (multiEntryMap.statement .authority "主体").auditModelOmissions = true := rfl
example : (multiEntryMap.subject .duty "事项").focus = .subject "事项" := rfl
example : (multiEntryMap.intro .authority "主体" "行使下列职权：").introductionSuffix = some "行使下列职权：" := rfl
example : multiEntryMap.decodeWrapped "甲" "" "" = none := by decide
example : permutedAtomsMap.decodeWrapped "第" "" "" = none := by decide
example : multiEntryMap.decodeWrapped "" "" "乙" = some [3] := by decide
example : multiEntryMap.decodeSplit "、" "" "" "" = none := by decide
example : multiEntryMap.decodeExact "触发短语" "甲" "触发短语" = some [1, 2] := by decide
example : multiEntryMap.decodeExact "触发短语" "甲" "其他短语" = none := by decide
example : multiEntryMap.decodeExact "" "甲" "" = none := by decide
example : multiEntryMap.decodeChain [] "甲" = none := by decide

end SelfTests

end CnLaw.LegalModel

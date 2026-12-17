-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import Std

/-! 差别待遇、歧视待遇清单（GPL 22 第2款、GPR 20 八项）。
每项结论三值：`some true` 成立，`some false` 已排除，`none` 待外部认定。
仅凭采购记录可判的：第1项（向谁发了什么版本的信息）、第4项（区域/行业限定的业绩奖项
作为加分或中标条件）、第5项（各供应商适用的审查/评审标准）、第6项（点名专利、商标、
品牌、供应商）。必须外部输入的：第2项（与项目具体特点和实际需要相适应、与履约有关）、
第3项（技术、服务"等"要求是否指向特定供应商或产品，含商务条款）、第7项中的"非法"、第8项兜底。条款标注（是否点名、
是否限定区域）本身来自文件抽取，假定已核对。 -/
namespace RuleGauge.Party

/-- Kleene 析取：有一项成立即成立；全部排除才排除；否则待定。 -/
@[legal_model] def anyOf (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some true) then some true
  else if xs.all (· == some false) then some false else none

theorem anyOf_true (xs : List (Option Bool)) : anyOf xs = some true ↔ some true ∈ xs := by
  unfold anyOf
  by_cases h : xs.contains (some true) = true
  · simp_all
  · simp only [h]
    have : some true ∉ xs := by simpa using h
    split <;> simp_all

theorem anyOf_false (xs : List (Option Bool)) :
    anyOf xs = some false ↔ ∀ x ∈ xs, x = some false := by
  unfold anyOf
  by_cases h : xs.contains (some true) = true
  · have m : some true ∈ xs := by simpa using h
    simp only [h, ite_true]
    constructor
    · intro e; cases e
    · intro all; cases all _ m
  · simp only [h]
    split <;> simp_all

theorem anyOf_some (xs : List (Option Bool)) (h : ∀ x ∈ xs, x.isSome = true) :
    (anyOf xs).isSome = true := by
  unfold anyOf
  split
  · rfl
  · rename_i no
    have all : xs.all (· == some false) = true := by
      simp only [List.all_eq_true, beq_iff_eq]
      intro x m
      obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp (h x m)
      cases b
      · rfl
      · exact absurd (by simpa using m) no
    simp [all]

/-- 条款在文件中的作用：资格/技术/商务/中标成交门槛、加分项、无约束力（如仅供参考）。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Use where
  | condition | bonus | inert
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Limit where
  | anywhere | region | industry
  deriving DecidableEq, Repr

/-- 采购文件中的一项条款。前五个字段可从文件读出（`techOrService` 只记录是否属第3项
明列的技术、服务要求，因"等"字不影响第3项结论）；后三个 `Option Bool` 为外部认定，
`none` 表示尚未认定。 -/
@[legal_model] structure Clause where
  use : Use
  techOrService : Bool
  meritBased : Bool
  limit : Limit
  designates : Bool
  restrictsForm : Bool
  lawful : Option Bool
  fits : Option Bool
  targets : Option Bool
  deriving Repr

@[legal_model] def Clause.binding (c : Clause) : Bool := c.use != .inert

/-- GPR 20 八项。 -/
@[legal_model, legal_non_action] inductive Ground where
  | unequalInfo | unfit | targeted | localMerit | unequalStandard | designation
  | formOrPlace | other
  deriving DecidableEq, Repr

@[legal_model] def grounds : List Ground :=
  [.unequalInfo, .unfit, .targeted, .localMerit, .unequalStandard, .designation,
   .formOrPlace, .other]

/-- 仅凭记录即可判定的项。 -/
@[legal_model] def Ground.byRecords : Ground → Bool
  | .unequalInfo | .localMerit | .unequalStandard | .designation => true
  | _ => false

/-- 单一条款在第2、3、4、6、7项下的结论。
第2项：`fits = some false` 即不相适应或与履约无关。
第3项：条文写"技术、服务等要求"，列举不封闭；商务等其他要求是否指向特定供应商、
特定产品同样交外部认定（`targets`），不因不是技术、服务条款就判已排除。
第4项：业绩或奖项限于特定区域或行业，且作为加分或中标、成交条件。
第6项：有约束力地限定或指定。
第7项：限定所有制、组织形式或所在地，"非法"与否由 `lawful` 给出。 -/
@[legal_model] def Clause.finding (c : Clause) : Ground → Option Bool
  | .unfit => if c.binding then c.fits.map (!·) else some false
  | .targeted => if c.binding then c.targets else some false
  | .localMerit => some (c.binding && c.meritBased && c.limit != .anywhere)
  | .designation => some (c.binding && c.designates)
  | .formOrPlace => if c.binding && c.restrictsForm then c.lawful.map (!·) else some false
  | _ => some false

/-- 一个采购项目的记录。`info`：(供应商, 所获项目信息版本)；`standards`：
(供应商, 适用的资格审查或评审标准版本)；`other`：第8项兜底的外部认定。 -/
@[legal_model] structure Conduct where
  info : List (Nat × Nat)
  standards : List (Nat × Nat)
  clauses : List Clause
  other : Option Bool
  deriving Repr

/-- 所有记录取同一版本。 -/
@[legal_model] def uniform (xs : List (Nat × Nat)) : Bool := xs.all fun p => xs.all fun q => p.2 == q.2

theorem uniform_iff (xs : List (Nat × Nat)) :
    uniform xs = true ↔ ∀ p ∈ xs, ∀ q ∈ xs, p.2 = q.2 := by
  simp [uniform]

@[legal_model] def Conduct.finding (c : Conduct) : Ground → Option Bool
  | .unequalInfo => some (!uniform c.info)
  | .unequalStandard => some (!uniform c.standards)
  | .other => c.other
  | g => anyOf (c.clauses.map (·.finding g))

/-- GPL 22 第2款、GPR 20：项目层面的结论。 -/
@[legal_model] def Conduct.verdict (c : Conduct) : Option Bool := anyOf (grounds.map c.finding)

/-- 记录可判的项永远不会停在"待定"。 -/
theorem records_decide (c : Conduct) (g : Ground) (h : g.byRecords = true) :
    (c.finding g).isSome = true := by
  cases g <;> simp [Ground.byRecords] at h
  all_goals first
    | rfl
    | exact anyOf_some _ (by simp [Clause.finding])

/-- 任何一项成立即整体成立，与其余外部认定是否给出无关。 -/
theorem one_ground_decides (c : Conduct) (g : Ground) (h : c.finding g = some true) :
    c.verdict = some true := by
  rw [Conduct.verdict, anyOf_true, List.mem_map]
  exact ⟨g, by cases g <;> simp [grounds], h⟩

theorem unequal_info_decides (c : Conduct) (h : uniform c.info = false) :
    c.verdict = some true :=
  one_ground_decides c .unequalInfo (by simp [Conduct.finding, h])

/-- 反向：要宣告"无差别歧视"，第2项对每一有约束力条款、以及第8项兜底，都必须已有
正面的外部认定。仅凭记录的检查器不能给出 `some false`。 -/
theorem clear_requires_judgement (c : Conduct) (h : c.verdict = some false) :
    c.other = some false ∧ ∀ k ∈ c.clauses, k.binding = true → k.fits = some true := by
  rw [Conduct.verdict, anyOf_false] at h
  have h2 := h _ (List.mem_map.mpr ⟨.unfit, by simp [grounds], rfl⟩)
  have h8 := h _ (List.mem_map.mpr ⟨.other, by simp [grounds], rfl⟩)
  refine ⟨h8, fun k m b => ?_⟩
  simp only [Conduct.finding, anyOf_false, List.mem_map] at h2
  have hk := h2 _ ⟨k, m, rfl⟩
  simp only [Clause.finding, b, ite_true] at hk
  cases e : k.fits with
  | none => simp [e] at hk
  | some v => cases v <;> simp_all

/-- GPL 23 允许要求"业绩情况"；GPR 20(4) 只禁止区域或行业限定的业绩奖项作为
加分或中标、成交条件。不限区域的业绩要求在第4项下排除，限区域即成立。 -/
theorem merit_limit (c : Clause) (hb : c.binding = true) (hm : c.meritBased = true) :
    c.finding .localMerit = some (c.limit != .anywhere) := by
  simp [Clause.finding, hb, hm]

/-- GPR 20(3)"等要求"不封闭：有约束力的商务条款指向特定供应商，第3项结论同技术、服务条款，
交外部认定，不判"已排除"。 -/
theorem targeted_open_list (c : Clause) (hb : c.binding = true) :
    c.finding .targeted = c.targets := by
  simp [Clause.finding, hb]

/-- 反向检验：有约束力的商务条款、尚未认定是否指向特定供应商，第3项为待定
（修复前判已排除）；认定指向即成立。 -/
theorem commercial_targeting_example :
    let c : Clause := ⟨.condition, false, false, .anywhere, false, false, none, some true, none⟩
    c.finding .targeted = none ∧ ({c with targets := some true}).finding .targeted = some true := by
  decide

/-- 仅供参考、无约束力的品牌提及不构成第6项"限定或者指定"。 -/
theorem inert_designation (c : Clause) (h : c.use = .inert) :
    c.finding .designation = some false := by
  simp [Clause.finding, Clause.binding, h]

end RuleGauge.Party

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Party.Discrimination

@[legal_model] def groundTerms : CnLaw.LegalModel (List RuleGauge.Party.Ground) :=
  ⟨{ source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 20, "条文"⟩,
      "第二十条采购人或者采购代理机构有下列情形之一的，属于以不合理的条件对供应商实行差别待遇或者歧视待遇：（一）就同一采购项目向供应商提供有差别的项目信息；（二）设定的资格、技术、商务条件与采购项目的具体特点和实际需要不相适应或者与合同履行无关；（三）采购需求中的技术、服务等要求指向特定供应商、特定产品；（四）以特定行政区域或者特定行业的业绩、奖项作为加分条件或者中标、成交条件；（五）对供应商采取不同的资格审查或者评审标准；（六）限定或者指定特定的专利、商标、品牌或者供应商；（七）非法限定供应商的所有制形式、组织形式或者所在地；（八）以其他不合理条件限制或者排斥潜在供应商。"⟩
     methods := [.literal, .systematic]
     conclusion := "第七项同时覆盖组织形式和所在地。第八项是否属于其他不合理条件须由外部认定。"
     scopeNote := "GPR-020，仅列举下表所对应的原文术语。" },
   [.unequalInfo, .unfit, .targeted, .localMerit, .unequalStandard, .designation, .formOrPlace, .other]⟩

@[legal_model] def groundTermsMapping : CnLaw.LegalModel.EnumerationMapping groundTerms where
  entries := [
    ("有差别的项目信息", [.unequalInfo]),
    ("设定的资格、技术、商务条件", [.unfit]),
    ("指向特定供应商", [.targeted]),
    ("特定行政区域或者特定行业", [.localMerit]),
    ("不同的资格审查或者评审标准", [.unequalStandard]),
    ("限定或者指定", [.designation]),
    ("所有制形式", [.formOrPlace]),
    ("其他不合理条件", [.other])]

@[legal_model] def ruleGPR020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 20, "条文"⟩,
      "采购人或者采购代理机构有下列情形之一的，属于以不合理的条件对供应商实行差别待遇或者歧视待遇：（一）就同一采购项目向供应商提供有差别的项目信息；（二）设定的资格、技术、商务条件与采购项目的具体特点和实际需要不相适应或者与合同履行无关；（三）采购需求中的技术、服务等要求指向特定供应商、特定产品；（四）以特定行政区域或者特定行业的业绩、奖项作为加分条件或者中标、成交条件；（五）对供应商采取不同的资格审查或者评审标准；（六）限定或者指定特定的专利、商标、品牌或者供应商；（七）非法限定供应商的所有制形式、组织形式或者所在地；（八）以其他不合理条件限制或者排斥潜在供应商。"⟩
    methods := [.literal, .systematic]
    conclusion := "八种差别歧视情形三值清单"
    scopeNote := "仅剩判断：第2项是否与项目具体特点和实际需要相适应或与合同履行有关、第3项技术服务等要求是否指向特定供应商或产品、第7项限定是否“非法”、第8项其他不合理条件；条款标注来自文件抽取" }
  (
    @RuleGauge.Party.anyOf,
    @RuleGauge.Party.grounds,
    @RuleGauge.Party.Ground.byRecords,
    @RuleGauge.Party.Clause.finding,
    @RuleGauge.Party.uniform,
    @RuleGauge.Party.Conduct.finding)

@[legal_model] def ruleGPL022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 22, "条文"⟩,
      "供应商参加政府采购活动应当具备下列条件：（一）具有独立承担民事责任的能力；（二）具有良好的商业信誉和健全的财务会计制度；（三）具有履行合同所必需的设备和专业技术能力；（四）有依法缴纳税收和社会保障资金的良好记录；（五）参加政府采购活动前三年内，在经营活动中没有重大违法记录；（六）法律、行政法规规定的其他条件。采购人可以根据采购项目的特殊要求，规定供应商的特定条件，但不得以不合理的条件对供应商实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项一般条件及特定条件不得差别或歧视待遇"
    scopeNote := "仅剩判断：民事责任能力、商业信誉、财务会计制度是否健全、设备与专业技术能力、纳税和社保记录是否良好（事实认定）、特定条件是否出于项目特殊要求及是否“不合理”；“参加前三年”起算点原文未定：GPL-022(五)/GPR-017(四)指向投标截止日，GPR-021第3句与GPR-072第2款（评审阶段资格变化须通知、未通知中标无效）指向评审阶段；qualifiedFor 默认两个起算点结论一致才判、不一致交人工核（律师清单第12条，reading := .pick .submission / .pick .review 固定一种）；财库〔2022〕3号施行日前按处罚领域较大数额标准（外部输入），未提供则结论不定"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 20, "条文"⟩,
      "采购人或者采购代理机构有下列情形之一的，属于以不合理的条件对供应商实行差别待遇或者歧视待遇：（一）就同一采购项目向供应商提供有差别的项目信息；（二）设定的资格、技术、商务条件与采购项目的具体特点和实际需要不相适应或者与合同履行无关；（三）采购需求中的技术、服务等要求指向特定供应商、特定产品；（四）以特定行政区域或者特定行业的业绩、奖项作为加分条件或者中标、成交条件；（五）对供应商采取不同的资格审查或者评审标准；（六）限定或者指定特定的专利、商标、品牌或者供应商；（七）非法限定供应商的所有制形式、组织形式或者所在地；（八）以其他不合理条件限制或者排斥潜在供应商。"⟩, .companionNorm, "八种差别歧视情形三值清单"⟩] }
  (
    @RuleGauge.Party.Clause.binding,
    @RuleGauge.Party.Conduct.verdict)

end RuleGauge.Sources.Party.Discrimination

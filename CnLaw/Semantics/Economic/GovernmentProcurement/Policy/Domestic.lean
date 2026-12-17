-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Rate

/-!
The domestic-product price preference, 国办发〔2025〕34号 (in force 2026-01-01).
Whether a product is a domestic product (第一部分: produced in China by a change
of attributes, component-cost ratio where one has been fixed, key components
and processes for listed products) is an external determination. So is the
category test of 第二部分 against the 政府采购品目分类目录.
-/
namespace RuleGauge.Policy

/-- One product offered in a lot. `inScope`: 第二部分 (goods category, including
    goods inside a services project, not in the nine excluded classes).
    `domestic`: 第一部分 conclusion. `cost`: 附件1 cost basis. -/
@[legal_model] structure Product where
  inScope : Bool := true
  domestic : Bool
  cost : Nat := 0
  deriving DecidableEq, Repr

/-- `declared`: 第四部分(二) 《关于符合本国产品标准的声明函》 or the prescribed
    proof was filed. It is a precondition of the preference, not of eligibility. -/
@[legal_model] structure DomOffer where
  products : List Product
  declared : Bool
  deriving DecidableEq, Repr

@[legal_model] def DomOffer.domesticCost (o : DomOffer) : Nat :=
  ((o.products.filter (fun p => p.inScope && p.domestic)).map (·.cost)).sum

@[legal_model] def DomOffer.allCost (o : DomOffer) : Nat := (o.products.map (·.cost)).sum

@[legal_model] def DomOffer.anyDomestic (o : DomOffer) : Bool := o.products.any (fun p => p.inScope && p.domestic)
@[legal_model] def DomOffer.anyForeign (o : DomOffer) : Bool := o.products.any (fun p => p.inScope && !p.domestic)

/-- 第三部分第一款："既有本国产品又有非本国产品参与竞争". Read at the level of the
    lot over the offers being evaluated. Reading adopted: whether a product is
    domestic is its 第一部分 attribute (`Product.domestic`), whether or not a
    declaration was filed; the declaration (第四部分(二)) only gates the
    deduction in `domesticTreatment`. The other reading, which counts only
    declared products as domestic, is `competingDeclared`. -/
@[legal_model] def competing (pool : List DomOffer) : Bool :=
  pool.any (·.anyDomestic) && pool.any (·.anyForeign)

/-- Alternative reading of 第三部分第一款 with 第四部分(二) "出具……《声明函》的，该产品
    视为本国产品": only products covered by a filed declaration count as domestic,
    every other in-scope product counts as non-domestic. Not adopted. -/
@[legal_model] def competingDeclared (pool : List DomOffer) : Bool :=
  pool.any (fun o => o.declared && o.anyDomestic) &&
    pool.any (fun o => o.anyForeign || (!o.declared && o.anyDomestic))

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive DomResult where | none | whole | unspecified
  deriving DecidableEq, Repr

/-- 多产品、本国产品成本占比不到80%时怎么处理（34号第三部分第二款未写）。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Below80 where
  /-- 不扣除。 -/
  | noDeduction
  /-- 旧做法：不选，`unspecified`（逐个产品扣的读法也落在这里）。 -/
  | undecided
  deriving DecidableEq, Repr

-- 建议口径（律师清单第34条，待律师确认）：多产品报价本国产品成本占比不到80%的不扣除（第二款是多产品报价的特别规定，只在达到80%时给扣除；山东、上海同此）；另一读法：`domesticTreatment … .undecided`（返回 unspecified，含"第一款逐个产品扣"的读法）
/-- 第三部分第一、二款. 第一款 grants 20% on "本国产品的报价"; an offer with no
    in-scope domestic product gets nothing, whether it has one product or
    several. A single domestic product gets 20% on its quote. Several products
    get 20% on the supplier's total quote for all products when domestic cost
    reaches 80% (inclusive) of its total product cost (第二款). With at least one
    domestic product but less than 80%, 第二款 is silent; 第一款 can be read as a
    20% deduction on the domestic items' own quotes, or 第二款 can be read as
    excluding any deduction below 80%. Default `.noDeduction`: `.none`; with
    `.undecided` the model does not choose: `unspecified`. -/
@[legal_model] def domesticTreatment (competition : Bool) (o : DomOffer) (below : Below80 := .noDeduction) :
    DomResult :=
  if !competition || !o.declared then .none
  else match o.products with
    | [] => .none
    | [p] => if p.inScope && p.domestic then .whole else .none
    | _ =>
      if !o.anyDomestic then .none
      else if 0 < o.allCost && 80 * o.allCost ≤ 100 * o.domesticCost then .whole
      else match below with
        | .noDeduction => .none
        | .undecided => .unspecified

/-- Basis points, when the text decides. -/
@[legal_model] def domesticBp : DomResult → Option Nat
  | .whole => some 2000
  | .none => some 0
  | .unspecified => none

/-- Only domestic products competing: no preference (34号第三部分第一款; the
    2026-01-21 国库司 reply says the same). -/
theorem all_domestic_none (pool : List DomOffer)
    (h : ∀ o ∈ pool, o.anyForeign = false) (o : DomOffer) :
    domesticTreatment (competing pool) o = .none := by
  have : competing pool = false := by
    cases e : pool.any (·.anyForeign)
    · simp [competing, e]
    · obtain ⟨x, hx, fx⟩ := List.any_eq_true.mp e
      simp_all
  simp [domesticTreatment, this]

/-- One foreign entrant switches the 20% on for every declared domestic
    single-product rival: the preference depends on who else bids. -/
theorem entrant_activates :
    let d : DomOffer := { products := [{ domestic := true }], declared := true }
    let f : DomOffer := { products := [{ domestic := false }], declared := false }
    domesticTreatment (competing [d, d]) d = .none ∧
    domesticTreatment (competing [d, d, f]) d = .whole := by decide

/-- The 80% cost test is inclusive; below it the text is silent: no deduction by default
    (律师清单第34条), `unspecified` under `.undecided`. -/
theorem eighty_boundary :
    let o (a b : Nat) : DomOffer :=
      { products := [{ domestic := true, cost := a }, { domestic := false, cost := b }],
        declared := true }
    domesticTreatment true (o 80 20) = .whole ∧
    domesticTreatment true (o 79 21) = .none ∧
    domesticTreatment true (o 79 21) .undecided = .unspecified := by decide

/-- Several products, none of them an in-scope domestic product (all foreign,
    or all in the nine excluded classes of 第二部分): no deduction, exactly as for
    a single such product. Before the fix this case fell to `unspecified`. -/
theorem no_domestic_none (c : Bool) (o : DomOffer) (h : o.anyDomestic = false)
    (b : Below80 := .noDeduction) : domesticTreatment c o b = .none := by
  unfold domesticTreatment
  cases c <;> cases hd : o.declared <;> simp only [Bool.not_false, Bool.not_true,
    Bool.or_true, Bool.or_false, ite_true, ite_false, Bool.false_eq_true]
  match e : o.products with
  | [] => rfl
  | [p] =>
    have : (p.inScope && p.domestic) = false := by
      simpa [DomOffer.anyDomestic, e] using h
    simp [this]
  | _ :: _ :: _ => simp [h]

/-- Counter-checks of the fix: two foreign products, and two excluded-class
    domestic products (e.g. 食品), each with a declaration filed. -/
theorem no_domestic_examples :
    domesticTreatment true
      { products := [{ domestic := false, cost := 50 }, { domestic := false, cost := 50 }],
        declared := true } = .none ∧
    domesticTreatment true
      { products := [{ inScope := false, domestic := true, cost := 50 },
                     { inScope := false, domestic := true, cost := 50 }],
        declared := true } = .none ∧
    domesticTreatment true
      { products := [{ domestic := true, cost := 1 }, { domestic := false, cost := 99 }],
        declared := true } .undecided = .unspecified := by decide

/-- The two readings of "本国产品参与竞争" differ: a declared domestic offer
    against an undeclared offer of a domestic product. On the product's
    attribute (adopted) only domestic products compete and nobody gets 20%; if
    only declared products count as domestic, the undeclared one is treated as
    non-domestic and the declared rival gets 20%. -/
theorem competing_readings_differ :
    let d : DomOffer := { products := [{ domestic := true }], declared := true }
    let u : DomOffer := { products := [{ domestic := true }], declared := false }
    competing [d, u] = false ∧ competingDeclared [d, u] = true ∧
    domesticTreatment (competing [d, u]) d = .none ∧
    domesticTreatment (competingDeclared [d, u]) d = .whole := by decide

/-- No declaration, no preference (第四部分(二)). -/
theorem undeclared_domestic (c : Bool) (o : DomOffer) (h : o.declared = false) :
    domesticTreatment c o = .none := by
  simp [domesticTreatment, h]

theorem domestic_cap (c : Bool) (o : DomOffer) (b : Nat)
    (h : domesticBp (domesticTreatment c o) = some b) : b = 0 ∨ b = 2000 := by
  cases e : domesticTreatment c o <;> simp_all [domesticBp]

end RuleGauge.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Policy.Domestic

@[legal_model] def ruleGB2534007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 1, "附件1"⟩,
      "附件1中国境内生产的组件成本核算基本规则产品在中国境内生产的组件成本，一般按照其二级组件的相关成本进行核算。按照产品的一级组件进行成本核算能够满足中国境内生产的组件成本判定需求的，可以按照一级组件的相关成本进行核算。一、产品的一级组件是指直接组成产品的组件。产品的二级组件是指直接组成产品一级组件的组件。一级组件不可分解的，视同二级组件。二、二级组件在中国境内生产的，其全部成本计入中国境内生产的组件成本；二级组件不在中国境内生产的，其成本不计入中国境内生产的组件成本。"⟩
    methods := [.literal, .systematic]
    conclusion := "按二级组件核算，境内生产的组件全额计入、境外的不计；产品级80%测试按产品成本另算，与组件占比是两层口径"
    scopeNote := "仅剩判断：按一级组件核算是否“能够满足判定需求”（level_choice_both_ways 表明这一选择可升可降）、产品总成本与组件成本的会计数据；第四条另行规定尚未出台" }
  (
    @RuleGauge.Policy.DomOffer.domesticCost,
    @RuleGauge.Policy.DomOffer.allCost)

@[legal_model] def ruleGB2534003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 3, "第三部分"⟩,
      "三、对本国产品的支持政策政府采购活动中既有本国产品又有非本国产品参与竞争的，依法对本国产品给予价格评审优惠，对本国产品的报价给予20%的价格扣除，用扣除后的价格参与评审。当采购项目或者采购包中含有多种产品，供应商为该采购项目或者采购包提供的符合本国产品标准的产品成本之和占该供应商提供的全部产品成本之和的比例达到80%以上时，依法对该供应商提供的全部产品给予价格评审优惠，即对该供应商提供的全部产品的总报价给予20%的价格扣除，用扣除后的价格参与评审。"⟩
    methods := [.literal, .systematic]
    conclusion := "混合竞争时对本国产品报价扣20%、无本国产品不扣、多产品成本80%以上对全部产品总报价扣、服务项目只扣其中本国货物部分、与小微叠加按原始报价相加"
    scopeNote := "仅剩判断：各产品是否属本国产品（见GB2534-001）、产品成本数据；有本国产品但成本未达80%时第二款未规定(第一款可读作逐项扣)，默认不扣除（律师清单第34条），Below80.undecided 记未规定；叠加口径依2026-01-21国库司答复(非规范性文件)" }
  (
    @RuleGauge.Policy.DomOffer.anyDomestic,
    @RuleGauge.Policy.DomOffer.anyForeign,
    @RuleGauge.Policy.competing,
    @RuleGauge.Policy.domesticTreatment,
    @RuleGauge.Policy.domesticBp)

@[legal_model] def ruleGB2534004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 4, "第四部分"⟩,
      "四、政策执行要求（一）产品在中国境内生产的组件成本核算规则。产品在中国境内生产的组件成本，按照《中国境内生产的组件成本核算基本规则》（见附件1）计算。（二）有关证明文件。采购人、采购代理机构应当在采购文件中明确要求供应商对其提供的产品出具《关于符合本国产品标准的声明函》（样式见附件2，以下简称《声明函》）或财政部会同有关部门规定的有关证明文件。出具符合要求的《声明函》或有关证明文件的，该产品视为本国产品，采购人、采购代理机构不得再要求供应商提供其他证明材料。供应商提供虚假《声明函》、虚假证明文件谋取中标、成交的，依照《中华人民共和国政府采购法》等法律法规规定追究相应责任。采购人、采购代理机构应当随中标、成交结果同时公告中标、成交供应商提供的《声明函》或有关证明文件。（三）平等对待各类经营主体。国有企业、民营企业、外资企业等各类经营主体平等享受对本国产品的政府采购支持政策。采购人、采购代理机构在政府采购信息发布、供应商资格条件确定和资格审查、评审标准等方面，要对各类经营主体一视同仁、平等对待，切实保障各类经营主体公平竞争。各地区、各部门要加强统筹协调，不得出台违反本通知规定的政策措施，在政府采购活动中不得指定品牌或者限制品牌注册地、所有者，不得以所有制形式、组织形式、股权结构、投资者国别以及其他不合理条件对供应商实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "成本核算、声明函、平等对待与国际条约"
    scopeNote := "仅剩判断：某条件是否属“其他不合理条件”、国际条约协定是否另有规定及其内容；判断是否混合竞争按产品实际属性不看声明函(另一读法competingDeclared结论不同)" }
  @RuleGauge.Policy.competingDeclared

end RuleGauge.Sources.Policy.Domestic

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Abandon.Count
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Procedure
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Review

/-!
Where a tender stops and why. One model for GPL 36 (废标), MOF87 41
(不得开标), MOF87 44 (不得评标), MOF87 43 (人数不足), MOF87 65 (停止评标)
and MOF87 29 (终止). Whether conduct "影响采购公正", whether a change is a
"重大变故", and whether the purchaser "不能支付" are external findings.
-/
namespace RuleGauge.Abandon

/-- Checkpoints of a tender, in order. `call`: notice issued, before the
    deadline (MOF87 29). `deadline`: receipt closes, bids counted before
    opening (MOF87 41). `opening`: qualification after opening (MOF87 44).
    `evaluation`: conformity, brand rule and price ceiling (MOF87 31, 63, 65).
    After a winner is fixed GPR 71(2)-(4) applies instead, outside this model. -/
@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Stage where
  | call | deadline | opening | evaluation
  deriving DecidableEq, Repr

@[legal_model] def stages : List Stage := [.call, .deadline, .opening, .evaluation]

/-- The reasons a tender can stop. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Ground where
  /-- GPL 36(4); MOF87 29 termination. -/
  | cancelled
  /-- GPL 36(2): unlawful or irregular conduct affecting fairness. -/
  | illegality
  /-- MOF87 41 and 43: fewer than 3 tenders at the deadline. -/
  | fewBids
  /-- GPL 36(1) first limb; MOF87 43, 44: fewer than 3 qualified. -/
  | fewQualified
  /-- GPL 36(1) second limb; MOF87 43 with 31 and 63: fewer than 3 valid. -/
  | fewResponsive
  /-- GPL 36(3): every price above budget and purchaser cannot pay. -/
  | overBudget
  /-- MOF87 65: tender documents block evaluation or break a mandatory rule. -/
  | fileDefect
  deriving DecidableEq, Repr

/-- The four GPL 36 grounds. MOF87 65 alone is not among them. -/
@[legal_model] def Ground.statutory : Ground → Bool
  | .fileDefect => false
  | _ => true

@[legal_model] def Ground.shortage : Ground → Bool
  | .fewBids | .fewQualified | .fewResponsive => true
  | _ => false

/-- MOF87 65 findings of the panel. -/
@[legal_model] structure FileDefect where
  ambiguous : Bool
  majorDefect : Bool
  blocksEvaluation : Bool
  mandatoryBreach : Bool
  deriving Repr, DecidableEq

/-- Whether and how MOF87 31 reaches the lot. The article speaks of bidders "提供相同品牌
    产品": it applies only where products with brands are supplied (a single product, or the
    core product named in the file of a multi-product lot), not to a services lot.
    `notApplicable`: no art. 31 (services, or no product brand); `lowestPrice`: para. 1, the
    other same-brand bids are void, so the count is by brand; `comprehensive`: para. 2, the
    bids stay valid and are "按一家投标人计算" (whether that feeds the "不足三家" count is the
    律师清单第17条 question, answered by `Facts.merge`). -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Brand31 where
  | notApplicable | lowestPrice | comprehensive
  deriving DecidableEq, Repr

/-- Established facts of one lot. `cancelledAt` and `illegalAt` record the
    checkpoint at which the event is established. `brand31` has no default: the caller must
    say whether the lot supplies branded products and under which evaluation method.
    修正（review3 r2 第3条）：此前 `merge` 默认 `true` 对所有项目生效，服务项目品牌一栏填同一个数也会
    按一家计、判"不足三家"停止评标。 -/
@[legal_model] structure Facts where
  filed : List Tenderer
  budget : Nat
  cap : Option Nat
  brand31 : Brand31
  -- 建议口径（律师清单第17条，待律师确认）：货物项目综合评分法下，同品牌（核心产品同品牌）投标人按一家计入"不足三家"（MOF87-031 第2款特别规定），可能导致停止评标；服务项目、无品牌产品不适用（`brand31 := .notApplicable`）；最低评标价法下其他同品牌投标无效，本来就按品牌计，与此开关无关；另一读法：`merge := false`（综合评分法下按供应商家数）
  merge : Bool := true
  cancelledAt : Option Stage
  illegalAt : Option Stage
  cannotPay : Bool
  file : FileDefect
  deriving Repr

@[legal_model] def Facts.top (x : Facts) : Nat := ceiling x.budget x.cap

/-- MOF87 44 count. -/
@[legal_model] def Facts.qualifiedCount (x : Facts) : Nat := (qualifiedPool x.filed).length

/-- Whether the conformity count is by brand: lowest price always (para. 1 voids the
    others), comprehensive scoring per the `merge` reading, never without art. 31. -/
@[legal_model] def Facts.byBrand (x : Facts) : Bool :=
  match x.brand31 with
  | .notApplicable => false
  | .lowestPrice => true
  | .comprehensive => x.merge

/-- MOF87 43 conformity count with MOF87 31 brand merging and 63(4) ceiling. -/
@[legal_model] def Facts.effective (x : Facts) : Nat := effectiveCount x.byBrand x.top x.filed

/-- Without art. 31 (e.g. a services lot) the count is by supplier, whatever the brand
    codes and whatever the `merge` reading. -/
theorem noBrandRuleBySupplier (x : Facts) (h : x.brand31 = .notApplicable) :
    x.effective = (validPool x.top x.filed).length := by
  simp [Facts.effective, Facts.byBrand, h, effectiveCount]

/-- Under lowest-price evaluation the `merge` reading changes nothing. -/
theorem lowestPriceIgnoresMerge (x : Facts) (b : Bool) (h : x.brand31 = .lowestPrice) :
    { x with merge := b }.effective = x.effective := by
  simp [Facts.effective, Facts.byBrand, h, Facts.top]

/-- GPL 36(3) "投标人的报价均超过了采购预算". -/
@[legal_model] def Facts.allOverBudget (x : Facts) : Bool :=
  !x.filed.isEmpty && x.filed.all (fun t => decide (x.budget < t.price))

/-- MOF87 65, reusing `Tender.stopForFile`. -/
@[legal_model] def Facts.fileStop (x : Facts) : Bool :=
  Tender.stopForFile x.file.ambiguous x.file.majorDefect x.file.blocksEvaluation
    x.file.mandatoryBreach

/-- Whether ground `g` is established at checkpoint `s`. Head counts are
    checked where the rule places them: MOF87 41 at the deadline, MOF87 44
    after opening, MOF87 31/43/63 in evaluation. -/
@[legal_model] def fires (x : Facts) : Ground → Stage → Bool
  | .cancelled, s => x.cancelledAt == some s
  | .illegality, s => x.illegalAt == some s
  | .fewBids, .deadline => decide (x.filed.length < 3)
  | .fewQualified, .opening => decide (x.qualifiedCount < 3)
  | .fewResponsive, .evaluation => decide (x.effective < 3)
  | .overBudget, .evaluation => x.allOverBudget && x.cannotPay
  | .fileDefect, .evaluation => x.fileStop
  | _, _ => false

/-- Order for naming the primary ground at one checkpoint. Cancellation is
    first because GPL 37 exempts it from retendering. -/
@[legal_model] def priority : List Ground :=
  [.cancelled, .illegality, .fewBids, .fewQualified, .fewResponsive, .overBudget, .fileDefect]

/-- First checkpoint at which something fires, and the primary ground there. -/
@[legal_model] def halt (x : Facts) : Option (Stage × Ground) :=
  stages.findSome? fun s => (priority.find? (fires x · s)).map (s, ·)

@[legal_model] def halted (x : Facts) : Bool := stages.any fun s => priority.any (fires x · s)

/-- Some GPL 36 ground is established at some checkpoint. -/
@[legal_model] def statutoryGround (x : Facts) : Bool :=
  stages.any fun s => priority.any fun g => g.statutory && fires x g s

@[legal_model] def primary (x : Facts) : Option Ground := (halt x).map Prod.snd

theorem halt_isSome (x : Facts) : (halt x).isSome = halted x := by
  rw [Bool.eq_iff_iff]
  simp only [halt, halted, List.findSome?_isSome_iff, Option.isSome_map, List.find?_isSome,
    List.any_eq_true]

/-- The primary ground is established, at the halting checkpoint, and is
    the first one in `priority` that is. -/
theorem halt_spec (x : Facts) (s : Stage) (g : Ground) (h : halt x = some (s, g)) :
    priority.find? (fires x · s) = some g := by
  obtain ⟨s', _, e⟩ := List.exists_of_findSome?_eq_some h
  cases f : priority.find? (fires x · s') with
  | none => simp [f] at e
  | some g' =>
    simp only [f, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact f

theorem primary_fires (x : Facts) (s : Stage) (g : Ground) (h : halt x = some (s, g)) :
    fires x g s = true := by
  have := List.find?_some (halt_spec x s g h)
  simpa using this

theorem anyStage (o : Option Stage) :
    (stages.any fun s => o == some s) = o.isSome := by
  cases o with
  | none => rfl
  | some a => cases a <;> rfl

/-- Flat form of `statutoryGround`. -/
theorem statutory_flat (x : Facts) : statutoryGround x =
    (x.cancelledAt.isSome || x.illegalAt.isSome || decide (x.filed.length < 3) ||
      decide (x.qualifiedCount < 3) || decide (x.effective < 3) ||
      (x.allOverBudget && x.cannotPay)) := by
  simp only [statutoryGround, stages, priority, Ground.statutory, fires, List.any_cons,
    List.any_nil, Bool.true_and, Bool.false_and, Bool.or_false]
  generalize x.cancelledAt = c
  generalize x.illegalAt = i
  generalize decide (x.filed.length < 3) = A
  generalize decide (x.qualifiedCount < 3) = B
  generalize decide (x.effective < 3) = C
  generalize (x.allOverBudget && x.cannotPay) = D
  rcases c with _ | ⟨_ | _ | _ | _⟩ <;> rcases i with _ | ⟨_ | _ | _ | _⟩ <;>
    cases A <;> cases B <;> cases C <;> cases D <;> rfl

/-- The established counts flow into the existing GPL 36 gate. -/
@[legal_model] def Facts.legacy (x : Facts) : Fulfil.FailureFacts :=
  ⟨x.qualifiedCount, x.effective, x.illegalAt.isSome, x.allOverBudget, x.cannotPay,
   x.cancelledAt.isSome⟩

/-- Unification with `Fulfil.mustAbort`: a GPL 36 ground is established at
    some checkpoint exactly when the four-limb gate fires on the counts. The
    MOF87 41 count adds nothing because it implies the MOF87 44 shortage. -/
theorem statutory_iff_legacy (x : Facts) :
    statutoryGround x = Fulfil.mustAbort x.legacy := by
  have hq : x.filed.length < 3 → x.qualifiedCount < 3 :=
    (shortage_propagates x.byBrand x.top x.filed).1
  rw [statutory_flat]
  simp only [Fulfil.mustAbort, Facts.legacy]
  grind

/-- Halting is exactly: the GPL 36 gate or the MOF87 65 stop. -/
theorem halted_iff (x : Facts) :
    halted x = (Fulfil.mustAbort x.legacy || x.fileStop) := by
  rw [← statutory_iff_legacy, statutory_flat]
  have e1 := anyStage x.cancelledAt
  have e2 := anyStage x.illegalAt
  simp only [halted, stages, priority, fires, List.any_cons, List.any_nil, Bool.or_false] at *
  generalize x.cancelledAt = c at *
  generalize x.illegalAt = i at *
  generalize decide (x.filed.length < 3) = A
  generalize decide (x.qualifiedCount < 3) = B
  generalize decide (x.effective < 3) = C
  generalize (x.allOverBudget && x.cannotPay) = D
  generalize x.fileStop = F
  cases c with
  | none => cases i with
    | none => cases A <;> cases B <;> cases C <;> cases D <;> cases F <;> rfl
    | some b => cases b <;> cases A <;> cases B <;> cases C <;> cases D <;> cases F <;> rfl
  | some a => cases i with
    | none => cases a <;> cases A <;> cases B <;> cases C <;> cases D <;> cases F <;> rfl
    | some b => cases a <;> cases b <;> simp

end RuleGauge.Abandon

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Abandon.Ground

@[legal_model] def ruleGPL036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 36, "条文"⟩,
      "在招标采购中，出现下列情形之一的，应予废标：（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；（二）出现影响采购公正的违法、违规行为的；（三）投标人的报价均超过了采购预算，采购人不能支付的；（四）因重大变故，采购任务取消的。废标后，采购人应当将废标理由通知所有投标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "招标采购四类废标事由按截止、开标后、评标三个检查点判定；向全体投标人告知理由"
    scopeNote := "影响公正、重大变故、不能支付为外部认定；第3项在87号令63条下被第1项吸收；第1项按供应商计数而87号令31条按品牌计数"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 41, "条文"⟩,
      "开标时，应当由投标人或者其推选的代表检查投标文件的密封情况；经确认无误后，由采购人或者采购代理机构工作人员当众拆封，宣布投标人名称、投标价格和招标文件规定的需要宣布的其他内容。投标人不足3家的，不得开标。"⟩, .companionNorm, "不足三家不得开标与开封宣读"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 44, "条文"⟩,
      "公开招标采购项目开标结束后，采购人或者采购代理机构应当依法对投标人的资格进行审查。合格投标人不足3家的，不得评标。"⟩, .companionNorm, "开标后资格审查与评标门槛；邀请招标本条未写，但法第36条（一）对一切招标采购要求合格供应商不少于三家，合格不足3家同样不得评标（与 Abandon 一致）"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 65, "条文"⟩,
      "评标委员会发现招标文件存在歧义、重大缺陷导致评标工作无法进行，或者招标文件内容违反国家有关强制性规定的，应当停止评标工作，与采购人或者采购代理机构沟通并作书面记录。采购人或者采购代理机构确认后，应当修改招标文件，重新组织采购活动。"⟩, .companionNorm, "评标中发现文件歧义重大缺陷或违反强制性规定即停评、沟通并记录；采购人或代理机构确认后修改文件重新组织采购，与其他同时成立的事由并存时不丢；未确认时停在沟通记录"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 43, "条文"⟩,
      "公开招标数额标准以上的采购项目，投标截止后投标人不足3家或者通过资格审查或符合性审查的投标人不足3家的，除采购任务取消情形外，按照以下方式处理：（一）招标文件存在不合理条款或者招标程序不符合规定的，采购人、采购代理机构改正后依法重新招标；（二）招标文件没有不合理条款、招标程序符合规定，需要采用其他采购方式采购的，采购人应当依法报财政部门批准。"⟩, .companionNorm, "公开招标数额标准以上的采购项目（不论公开招标还是邀请招标）截止、资格审查、符合性审查三种不足3家；任务取消除外；文件或程序有错改正后重招，否则报财政部门批准转方式；改正义务看停止检查点上所有成立的事由，不只看排第一的主事由"⟩] }
  (
    @RuleGauge.Abandon.stages,
    @RuleGauge.Abandon.Ground.statutory,
    @RuleGauge.Abandon.Ground.shortage,
    @RuleGauge.Abandon.Facts.qualifiedCount,
    @RuleGauge.Abandon.Facts.allOverBudget,
    @RuleGauge.Abandon.fires,
    @RuleGauge.Abandon.priority,
    @RuleGauge.Abandon.halt,
    @RuleGauge.Abandon.halted,
    @RuleGauge.Abandon.statutoryGround,
    @RuleGauge.Abandon.primary,
    @RuleGauge.Abandon.Facts.legacy)

@[legal_model] def ruleMOF87043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 43, "条文"⟩,
      "公开招标数额标准以上的采购项目，投标截止后投标人不足3家或者通过资格审查或符合性审查的投标人不足3家的，除采购任务取消情形外，按照以下方式处理：（一）招标文件存在不合理条款或者招标程序不符合规定的，采购人、采购代理机构改正后依法重新招标；（二）招标文件没有不合理条款、招标程序符合规定，需要采用其他采购方式采购的，采购人应当依法报财政部门批准。"⟩
    methods := [.literal, .systematic]
    conclusion := "公开招标数额标准以上的采购项目（不论公开招标还是邀请招标）截止、资格审查、符合性审查三种不足3家；任务取消除外；文件或程序有错改正后重招，否则报财政部门批准转方式；改正义务看停止检查点上所有成立的事由，不只看排第一的主事由"
    scopeNote := "是否达公开招标数额标准、条款是否不合理、程序是否合规为外部认定；综合评分法下同品牌按一家计是否适用本条计数待官方解释" }
  (
    @RuleGauge.Abandon.Facts.top,
    @RuleGauge.Abandon.Facts.byBrand,
    @RuleGauge.Abandon.Facts.effective)

@[legal_model] def ruleMOF87065 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 65, "条文"⟩,
      "评标委员会发现招标文件存在歧义、重大缺陷导致评标工作无法进行，或者招标文件内容违反国家有关强制性规定的，应当停止评标工作，与采购人或者采购代理机构沟通并作书面记录。采购人或者采购代理机构确认后，应当修改招标文件，重新组织采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "评标中发现文件歧义重大缺陷或违反强制性规定即停评、沟通并记录；采购人或代理机构确认后修改文件重新组织采购，与其他同时成立的事由并存时不丢；未确认时停在沟通记录"
    scopeNote := "仅剩判断：招标文件是否存在\"歧义、重大缺陷\"并\"导致评标工作无法进行\"、是否违反强制性规定、采购人是否确认；重新组织采购活动是否允许经批准改方式未明，本模型按修改后重招（解释选择）；采购人不予确认时如何继续未规定" }
  @RuleGauge.Abandon.Facts.fileStop

end RuleGauge.Sources.Abandon.Ground

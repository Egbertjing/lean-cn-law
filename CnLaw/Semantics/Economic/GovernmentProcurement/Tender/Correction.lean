-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import Std
namespace RuleGauge.Tender

@[legal_model] def mustClarify (unclear inconsistent obvious : Bool) := unclear || inconsistent || obvious

@[legal_model] def responseOK (written stamped representative inScope unchanged : Bool) :=
  written && (stamped || representative) && inScope && unchanged

/-- The sheet and the corresponding body amount are both extracted before
    correction. One line item, positive quantity, same unit and currency.
    For multiple lines or ambiguous OCR use outside-scope review. -/
@[legal_model] structure Amount where
  figures : Nat
  words : Option Nat
  deriving Repr, DecidableEq

@[legal_model] def Amount.canonical (x : Amount) : Nat := x.words.getD x.figures

@[legal_model] structure Quote where
  sheet : Amount
  body : Amount
  quantity : Nat
  unitPrice : Nat
  displaced : Bool
  alternativeRule : Bool
  deriving Repr

@[legal_model] structure Corrected where
  total : Nat
  unitPrice : Nat
  deriving Repr, DecidableEq

@[legal_model] def inconsistent (q : Quote) :=
  q.sheet.figures != q.body.figures || q.sheet.canonical != q.body.canonical ||
  q.sheet.canonical != q.sheet.figures || q.displaced ||
  q.quantity * q.unitPrice != q.sheet.canonical

/-- After taking the sheet and amount in words, a known decimal displacement
    changes the *unit* before recalculating. No implicit rounding. -/
@[legal_model] def defaultCorrection (q : Quote) : Option Corrected :=
  if q.quantity == 0 || q.alternativeRule then none
  else if q.displaced then
    let p := q.sheet.canonical / q.quantity
    if q.quantity * p == q.sheet.canonical then some ⟨q.sheet.canonical,p⟩ else none
  else some ⟨q.quantity * q.unitPrice,q.unitPrice⟩

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Confirmation where
  | missing | declined | supplied (written stamp representative inScope unchanged : Bool)
  deriving DecidableEq, Repr

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Treatment where
  | review | awaitConfirmation | rejected | binding (price : Nat)
  deriving DecidableEq, Repr

@[legal_model] def correction (q : Quote) (c : Confirmation) : Treatment :=
  if !inconsistent q && q.quantity > 0 then .binding q.sheet.figures
  else match defaultCorrection q with
  | none => .review
  | some result =>
    match c with
    | .missing => .awaitConfirmation
    | .declined => .rejected
    | .supplied w s r i u =>
      if responseOK w s r i u then .binding result.total else .review

theorem reconciled (q : Quote) (r : Corrected) (h : defaultCorrection q = some r) :
    q.quantity > 0 ∧ r.total = q.quantity * r.unitPrice := by
  unfold defaultCorrection at h
  split at h
  · contradiction
  rename_i guard
  simp at guard
  refine ⟨by omega, ?_⟩
  split at h
  · dsimp only at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst r
      exact (eq_of_beq he).symm
    · contradiction
  · simp only [Option.some.injEq] at h
    subst r
    rfl

theorem displacedFollowsSheet (q : Quote) (r : Corrected)
    (shift : q.displaced = true) (ok : defaultCorrection q = some r) :
    r.total = q.sheet.canonical := by
  simp only [defaultCorrection, shift, ↓reduceIte] at ok
  split at ok
  · contradiction
  · split at ok
    · simp only [Option.some.injEq] at ok
      subst r
      rfl
    · contradiction

theorem mustWait (q : Quote) (r : Corrected)
    (mixed : inconsistent q = true) (ok : defaultCorrection q = some r) :
    correction q .missing = .awaitConfirmation ∧ correction q .declined = .rejected := by
  simp [correction, mixed, ok]

theorem wrongOrderChangesPrice (price units : Nat) (hp : price > 0) (hu : units > 0) :
    let q : Quote := ⟨⟨10 * (units * price), some (units * price)⟩, ⟨0, none⟩,
      units, 10 * price, true, false⟩
    defaultCorrection q = some ⟨units*price,price⟩ ∧
    q.quantity * q.unitPrice ≠ units * price := by
  have pos := Nat.mul_pos hu hp
  have div : units * price / units = price := Nat.mul_div_cancel_left _ hu
  simp [defaultCorrection, Amount.canonical, div, Nat.ne_of_gt hu]
  rw [Nat.mul_left_comm]
  omega

theorem noSilentRounding :
    defaultCorrection ⟨⟨100,none⟩,⟨100,none⟩,3,333,true,false⟩ = none := by decide +kernel

end RuleGauge.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Tender.Correction

@[legal_model] def ruleMOF87051 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 51, "条文"⟩,
      "对于投标文件中含义不明确、同类问题表述不一致或者有明显文字和计算错误的内容，评标委员会应当以书面形式要求投标人作出必要的澄清、说明或者补正。投标人的澄清、说明或者补正应当采用书面形式，并加盖公章，或者由法定代表人或其授权的代表签字。投标人的澄清、说明或者补正不得超出投标文件的范围或者改变投标文件的实质性内容。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面澄清授权范围与实质不变"
    scopeNote := "仅剩判断：内容是否\"含义不明确\"、表述是否\"不一致\"、错误是否\"明显\"、澄清是否超出投标文件范围或改变实质性内容"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 59, "条文"⟩,
      "投标文件报价出现前后不一致的，除招标文件另有规定外，按照下列规定修正：（一）投标文件中开标一览表（报价表）内容与投标文件中相应内容不一致的，以开标一览表（报价表）为准；（二）大写金额和小写金额不一致的，以大写金额为准；（三）单价金额小数点或者百分比有明显错位的，以开标一览表的总价为准，并修改单价；（四）总价金额与按单价汇总金额不一致的，以单价金额计算结果为准。同时出现两种以上不一致的，按照前款规定的顺序修正。修正后的报价按照本办法第五十一条第二款的规定经投标人确认后产生约束力，投标人不确认的，其投标无效。"⟩, .relatedProvision, "单行报价单价修复及确认"⟩] }
  (
    @RuleGauge.Tender.mustClarify,
    @RuleGauge.Tender.responseOK,
    @RuleGauge.Tender.inconsistent)

@[legal_model] def ruleMOF87059 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 59, "条文"⟩,
      "投标文件报价出现前后不一致的，除招标文件另有规定外，按照下列规定修正：（一）投标文件中开标一览表（报价表）内容与投标文件中相应内容不一致的，以开标一览表（报价表）为准；（二）大写金额和小写金额不一致的，以大写金额为准；（三）单价金额小数点或者百分比有明显错位的，以开标一览表的总价为准，并修改单价；（四）总价金额与按单价汇总金额不一致的，以单价金额计算结果为准。同时出现两种以上不一致的，按照前款规定的顺序修正。修正后的报价按照本办法第五十一条第二款的规定经投标人确认后产生约束力，投标人不确认的，其投标无效。"⟩
    methods := [.literal, .systematic]
    conclusion := "单行报价单价修复及确认"
    scopeNote := "仅剩判断：小数点或百分比是否\"明显\"错位；多行时错位单价归属哪一行原文未定，转人工；招标文件另有规定时按其规定（外部）" }
  (
    @RuleGauge.Tender.Amount.canonical,
    @RuleGauge.Tender.defaultCorrection,
    @RuleGauge.Tender.correction)

end RuleGauge.Sources.Tender.Correction

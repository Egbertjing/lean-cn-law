import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Economic.Taxation.TaxRecovery

/-!
# 《中华人民共和国税收征收管理法》税额核定、财产措施与退补税
2015-04-24 修正施行。第35、38至40、51、52条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_1dbea81872cb4fda9ab3ccc45c627531.html

逐笔核对同一主体、同一义务、同一阶段的事实。相冲突的证据不得填作已核实。
三值结果只描述所问条件。未满足某条的授权条件不能推出免税或其他程序违法。
-/

namespace CnLaw.Semantics.TaxCollection.Procedure
open CnLaw CnLaw.Organization

/-- 按第35条第1款项序区分核定事由。 -/
@[legal_model, legal_non_action] inductive Ground where
  | optional | missing | obstruction | unreadable | defaulted | understated
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 35 "1"
         "纳税人有下列情形之一的，税务机关有权核定其应纳税额"
     methods := [.literal]
     conclusion := "任一项成立即可支持核定权，逐项检查。"
     scopeNote := "只列本款事由，不决定具体核定方法。"
     supporting := [
       ⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 35 "1.1"
         "（一）依照法律、行政法规的规定可以不设置帐簿的；", .relatedProvision, "第1项核定依据。"⟩,
       ⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 35 "1.2"
         "（二）依照法律、行政法规的规定应当设置帐簿但未设置的；", .relatedProvision, "第2项核定依据。"⟩,
       ⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 35 "1.3"
         "（三）擅自销毁帐簿或者拒不提供纳税资料的；", .relatedProvision, "第3项核定依据。"⟩,
       ⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 35 "1.4"
         "（四）虽设置帐簿，但帐目混乱或者成本资料、收入凭证、费用凭证残缺不全，难以查帐的；", .relatedProvision, "第4项核定依据。"⟩,
       ⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 35 "1.5"
         "（五）发生纳税义务，未按照规定的期限办理纳税申报，经税务机关责令限期申报，逾期仍不申报的；", .relatedProvision, "第5项核定依据。"⟩,
       ⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 35 "1.6"
         "（六）纳税人申报的计税依据明显偏低，又无正当理由的。", .relatedProvision, "第6项核定依据。"⟩] },
   [.optional, .missing, .obstruction, .unreadable, .defaulted, .understated]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [
      ("可以不设置帐簿", [.optional]),
      ("应当设置帐簿但未设置", [.missing]),
      ("擅自销毁帐簿或者拒不提供纳税资料", [.obstruction]),
      ("难以查帐", [.unreadable]),
      ("逾期仍不申报", [.defaulted]),
      ("明显偏低，又无正当理由", [.understated])] }

/-- 已确认是纳税人时核查。设帐义务否定表示依法可不设，同一帐簿只取一种状态。
资料残缺指本款列明的成本资料、收入凭证或费用凭证问题。 -/
@[legal_model] structure Assessment where
  booksRequired : FactStatus
  kept : FactStatus
  destroyedWithoutLeave : FactStatus
  refused : FactStatus
  disordered : FactStatus
  deficientRecords : FactStatus
  difficultAudit : FactStatus
  liability : FactStatus
  missedFiling : FactStatus
  orderedToFile : FactStatus
  stillUnfiledAfterOrder : FactStatus
  markedlyLow : FactStatus
  justified : FactStatus

@[legal_model] def basis (f : Assessment) : Ground → FactStatus
  | .optional => f.booksRequired.not
  | .missing => f.booksRequired.and f.kept.not
  | .obstruction => f.destroyedWithoutLeave.or f.refused
  | .unreadable => f.kept.and ((f.disordered.or f.deficientRecords).and f.difficultAudit)
  | .defaulted => FactStatus.all [f.liability, f.missedFiling, f.orderedToFile, f.stillUnfiledAfterOrder]
  | .understated => f.markedlyLow.and f.justified.not

@[legal_model] def assessment : LegalModel (Assessment → FactStatus) :=
  ⟨{ source := grounds.reading.source
     supporting := grounds.reading.supporting
     methods := [.literal]
     conclusion := "第四项把难以查帐作为两类帐证问题的共同结果。第五项须经责令后仍逾期，第六项须无正当理由。"
     scopeNote := "限纳税人。各项分别核验，不以未申报本身代替责令。"
     externalFacts := ["设帐法定义务、帐证状态、申报与责令时序、计税依据及理由均须另核。"] },
   fun f => (grounds.expected.map (basis f)).foldr FactStatus.or .negated⟩

@[legal_auxiliary "三值析取的真值表，供核对各项组合使用"]
private theorem eitherEstablished (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem assessment_iff (f : Assessment) :
    assessment.expected f = .established ↔ ∃ g, basis f g = .established := by
  simp only [assessment, grounds, List.map, List.foldr, eitherEstablished]
  constructor
  · rintro (h|h|h|h|h|h|h)
    · exact ⟨.optional, h⟩
    · exact ⟨.missing, h⟩
    · exact ⟨.obstruction, h⟩
    · exact ⟨.unreadable, h⟩
    · exact ⟨.defaulted, h⟩
    · exact ⟨.understated, h⟩
    · contradiction
  · rintro ⟨g, h⟩
    cases g <;> simp [h]

theorem accounting_grounds (f : Assessment) :
    (basis f .optional = .established ↔ f.booksRequired = .negated) ∧
    (basis f .missing = .established ↔ f.booksRequired = .established ∧ f.kept = .negated) ∧
    (basis f .obstruction = .established ↔ f.destroyedWithoutLeave = .established ∨
      f.refused = .established) ∧
    (basis f .unreadable = .established ↔ f.kept = .established ∧
      (f.disordered = .established ∨ f.deficientRecords = .established) ∧
      f.difficultAudit = .established) := by
  simp only [basis, FactStatus.and_eq_established_iff, eitherEstablished]
  cases f.booksRequired <;> cases f.kept <;> simp [FactStatus.not]

theorem filing_steps (f : Assessment) :
    basis f .defaulted = .established ↔ f.liability = .established ∧
      f.missedFiling = .established ∧ f.orderedToFile = .established ∧
      f.stillUnfiledAfterOrder = .established := by
  simp [basis, FactStatus.all_eq_established_iff]

theorem low_without_proof (f : Assessment) :
    basis { f with markedlyLow := .established, justified := .undetermined } .understated =
      .undetermined := by rfl

/-- 只核第38、40条所称批准。两项分别指本次获县级、县级以上更高层级税务局
（分局）局长批准。下级签字不填作这两类批准。 -/
@[legal_model] def approval : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 38 "1"
         "经县以上税务局（分局）局长批准"
     supporting := [⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 40 "1"
         "经县以上税务局（分局）局长批准", .relatedProvision, "强制执行另核本次批准。"⟩]
     methods := [.literal]
     conclusion := "县以上含县级，任一适格层级的局长批准即可满足层级条件。"
     scopeNote := "不核具体管辖和授权代签。" },
   FactStatus.or⟩

/-- 只问本次拟采取措施的财产是否通过程序前提与生活必需品排除两项检查。
已核定的生产经营纳税人。责令、责成均指实际发生，迹象须在责令限期内发现。 -/
@[legal_model] structure Preservation where
  businessTaxpayer : FactStatus
  groundedEvasionRisk : FactStatus
  orderedBeforeTaxPeriod : FactStatus
  clearTransferOrConcealmentSignsInTime : FactStatus
  securityDemanded : FactStatus
  unableToSecure : FactStatus
  county : FactStatus
  higher : FactStatus
  essential : FactStatus

@[legal_model] def preservation : LegalModel (Preservation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 38 "1"
         "税务机关有根据认为从事生产、经营的纳税人有逃避纳税义务行为的，可以在规定的纳税期之前，责令限期缴纳应纳税款；在限期内发现纳税人有明显的转移、隐匿其应纳税的商品、货物以及其他财产或者应纳税的收入的迹象的，税务机关可以责成纳税人提供纳税担保。如果纳税人不能提供纳税担保，经县以上税务局（分局）局长批准，税务机关可以采取下列税收保全措施"
     supporting := [⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 38 "3"
         "个人及其所扶养家属维持生活必需的住房和用品，不在税收保全措施的范围之内。", .relatedProvision, "排除个人及扶养家属的必需住房和用品。"⟩]
     methods := [.literal]
     conclusion := "沿先责令、再责成担保的路径，不能提供担保还须批准，批准不能消除财产排除。"
     scopeNote := "只查第1款前段与第3款，不认定具体措施、等值范围或其他授权。"
     externalFacts := ["逃避义务根据、法定财产或收入转移隐匿迹象、各步骤顺序、担保能力、批准与必需性。"] },
   fun f => if f.businessTaxpayer = .established then
     FactStatus.all [f.groundedEvasionRisk, f.orderedBeforeTaxPeriod,
     f.clearTransferOrConcealmentSignsInTime, f.securityDemanded, f.unableToSecure,
     approval.expected f.county f.higher, f.essential.not]
    else .undetermined⟩

theorem preservation_iff (f : Preservation) :
    preservation.expected f = .established ↔
      f.businessTaxpayer = .established ∧ f.groundedEvasionRisk = .established ∧ f.orderedBeforeTaxPeriod = .established ∧
      f.clearTransferOrConcealmentSignsInTime = .established ∧
      f.securityDemanded = .established ∧ f.unableToSecure = .established ∧
      (f.county = .established ∨ f.higher = .established) ∧ f.essential = .negated := by
  cases b : f.businessTaxpayer <;> cases h : f.essential <;>
    simp [preservation, b, FactStatus.all_eq_established_iff, approval, eitherEstablished, h,
      FactStatus.not]

/-- 已采取保全。只问立即解除义务是否触发。 -/
@[legal_model] def release : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 38 "2"
         "纳税人在前款规定的限期内缴纳税款的，税务机关必须立即解除税收保全措施"
     methods := [.literal]
     conclusion := "已有保全且在前款限期内缴税才触发本句立即解除义务。"
     scopeNote := "不推断逾期后如何处分。" },
   fun imposed paidInTime => imposed.and paidInTime⟩

@[legal_model] def compensation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 39 "1"
         "纳税人在限期内已缴纳税款，税务机关未立即解除税收保全措施，使纳税人的合法利益遭受损失的，税务机关应当承担赔偿责任。"
     supporting := [⟨release.reading.source, .relatedProvision, "核对解除义务的触发。"⟩]
     methods := [.literal, .systematic]
     conclusion := "解除义务触发后，还须未立即解除并因此损害合法利益。"
     externalFacts := ["是否实际保全、限内缴税、立即解除及归因于迟延的直接损失。"]
     scopeNote := "仅核本条责任要件，不计算赔偿额。" },
   fun imposed paid released loss =>
     if loss = .established ∧ (imposed = .negated ∨ released = .established) then
       .undetermined
     else ((release.expected imposed paid).and released.not).and loss⟩

theorem compensation_iff (i p r l : FactStatus) :
    compensation.expected i p r l = .established ↔
      ((i = .established ∧ p = .established) ∧ r = .negated) ∧ l = .established := by
  cases i <;> cases p <;> cases r <;> cases l <;> decide

theorem conflicting_release (p : FactStatus) :
    compensation.expected .established p .established .established = .undetermined ∧
    compensation.expected .negated p .negated .established = .undetermined := by
  cases p <;> decide

/-- 第40条按本笔义务选择身份，不据同一人另有身份推断本笔义务。 -/
@[legal_model, legal_non_action] inductive Capacity where
  | business | withholding | guarantor
  deriving DecidableEq, Repr

@[legal_model] def capacities : LegalModel (List Capacity) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 40 "1"
         "从事生产、经营的纳税人、扣缴义务人未按照规定的期限缴纳或者解缴税款，纳税担保人未按照规定的期限缴纳所担保的税款"
     methods := [.literal]
     conclusion := "区分经营纳税、扣缴和担保三种身份。"
     scopeNote := "仅第40条第1款。" },
   [.business, .withholding, .guarantor]⟩

@[legal_model] def capacityTerms : LegalModel.EnumerationMapping capacities :=
  { entries := [("从事生产、经营的纳税人", [.business]), ("扣缴义务人", [.withholding]),
      ("纳税担保人", [.guarantor])] }

/-- 原期限分别核对缴纳、解缴和缴纳担保税款。后两步指就该义务责令及责令后逾期。 -/
@[legal_model] structure Enforcement where
  capacity : Option Capacity
  missedPayment : FactStatus
  missedRemittance : FactStatus
  missedGuaranteedPayment : FactStatus
  ordered : FactStatus
  stillOverdue : FactStatus
  county : FactStatus
  higher : FactStatus
  essential : FactStatus

@[legal_model] def enforcement : LegalModel (Enforcement → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 40 "1"
         "从事生产、经营的纳税人、扣缴义务人未按照规定的期限缴纳或者解缴税款，纳税担保人未按照规定的期限缴纳所担保的税款，由税务机关责令限期缴纳，逾期仍未缴纳的，经县以上税务局（分局）局长批准，税务机关可以采取下列强制执行措施"
     supporting := [⟨.inEdition ⟨"cn_05_012", "2015-04-24"⟩ 40 "3"
         "个人及其所扶养家属维持生活必需的住房和用品，不在强制执行措施的范围之内。", .relatedProvision, "执行亦排除生活必需住房和用品。"⟩]
     methods := [.literal]
     conclusion := "按身份选原期限，责令后再逾期且获批准仍须排除必需财产。"
     scopeNote := "只核第1款前段和第3款，不判具体执行方式及滞纳金。"
     externalFacts := ["身份不明或不属所列身份填空，按本次义务核实两次期限、批准与必需性。"] },
   fun f => match f.capacity with
    | none => .undetermined
    | some c =>
      let missed := match c with
        | .business => f.missedPayment
        | .withholding => f.missedRemittance
        | .guarantor => f.missedGuaranteedPayment
      FactStatus.all [missed, f.ordered, f.stillOverdue,
        approval.expected f.county f.higher, f.essential.not]⟩

theorem enforcement_iff (f : Enforcement) (c : Capacity) :
    enforcement.expected { f with capacity := some c } = .established ↔
      (match c with
       | .business => f.missedPayment
       | .withholding => f.missedRemittance
       | .guarantor => f.missedGuaranteedPayment) = .established ∧
      f.ordered = .established ∧ f.stillOverdue = .established ∧
      (f.county = .established ∨ f.higher = .established) ∧ f.essential = .negated := by
  cases c <;> simp only [enforcement, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, approval, eitherEstablished] <;>
    cases f.essential <;> simp [FactStatus.not]

theorem unknown_capacity (f : Enforcement) :
    enforcement.expected { f with capacity := none } = .undetermined := by rfl

theorem essentials_protected (p : Preservation) (f : Enforcement) (c : Capacity) :
    preservation.expected { p with essential := .established } ≠ .established ∧
    enforcement.expected { f with capacity := some c, essential := .established } ≠
      .established := by
  constructor
  · simp [preservation_iff]
  · exact fun h => by
      have ht := (enforcement_iff { f with essential := .established } c).mp h
      simp at ht

example : enforcement.expected ⟨some .guarantor, .established, .established, .negated,
    .established, .established, .established, .negated, .negated⟩ = .negated := by decide

/-- 传入经核实的事件日减法定末日的日序差。起算前或末日未核定一律不传差值。 -/
@[legal_auxiliary "比较经外部核准的有符号日序差，不换算年数或接受年月日"]
def onOrBefore : Option Int → FactStatus
  | none => .undetermined
  | some delta => .ofBool (decide (delta ≤ 0))

/-- 已确认多缴。分别输出机关发现后的立即退还义务、纳税人请求退还的时间条件。
后者按发现日，不按申请日。 -/
@[legal_model] def refund : LegalModel (FactStatus → Option Int → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 51 "1"
         "纳税人超过应纳税额缴纳的税款，税务机关发现后应当立即退还；纳税人自结算缴纳税款之日起三年内发现的，可以向税务机关要求退还多缴的税款并加算银行同期存款利息"
     methods := [.literal]
     conclusion := "三年内限定纳税人发现，含届满日，不移用于税务机关发现。"
     scopeNote := "仅核两条触发路径，不决定利息、查实、抵扣或国库手续。"
     externalFacts := ["机关发现事实，纳税人发现日相对结算缴纳之日起三年法定末日的日序差。"] },
   fun authority delta => (authority, onOrBefore delta)⟩

theorem refund_boundary (a : FactStatus) (d : Int) :
    ((refund.expected a (some d)).2 = .established ↔ d ≤ 0) ∧
    refund.expected a (some (-1)) = (a, .established) ∧
    refund.expected a (some 0) = (a, .established) ∧
    refund.expected a (some 1) = (a, .negated) ∧
    refund.expected a none = (a, .undetermined) := by
  by_cases h : d ≤ 0 <;> simp [refund, onOrBefore, FactStatus.ofBool, h]

/-- 已核实纳税人或扣缴义务人未缴或少缴。输入为税务机关责任与欠税的因果认定、
要求补缴日相对三年末日的日序差。输出补缴条件与禁止加收滞纳金的适用。 -/
@[legal_model] def authorityError :
    LegalModel (FactStatus → Option Int → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 52 "1"
         "因税务机关的责任，致使纳税人、扣缴义务人未缴或者少缴税款的，税务机关在三年内可以要求纳税人、扣缴义务人补缴税款，但是不得加收滞纳金。"
     methods := [.literal]
     conclusion := "机关责任路径的三年限制补缴请求，禁止加收不因超过三年解除。"
     scopeNote := "第二项否定只表示不能援本款禁收，不授权加收。"
     externalFacts := ["责任归属及自应缴未缴或少缴之日起计算的法定末日。"] },
   fun caused delta => (caused.and (onOrBefore delta), caused)⟩

theorem no_surcharge (d : Option Int) :
    (authorityError.expected .established d).2 = .established ∧
    ((authorityError.expected .established d).1 = .established ↔
      ∃ n : Int, d = some n ∧ n ≤ 0) := by
  cases d with
  | none => simp [authorityError, FactStatus.established_and, onOrBefore]
  | some n =>
    by_cases h : n ≤ 0 <;> simp [authorityError, FactStatus.established_and, onOrBefore, FactStatus.ofBool, h]

theorem missing_deadline (a : FactStatus) :
    authorityError.expected a none = (a.and .undetermined, a) ∧
    authorityError.expected a (some (-1)) = (a, a) ∧
    authorityError.expected a (some 0) = (a, a) ∧
    authorityError.expected a (some 1) = (.negated, a) := by
  cases a <;> decide

/-- 已认定第2款失误。复用既有累计金额和期限分类，另查延长是否实际覆盖本次追征。
日序非年月日编码，金额为分。 -/
@[legal_model] def mistake :
    LegalModel (Nat → TaxRecovery.Dates → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 52 "2"
         "因纳税人、扣缴义务人计算错误等失误，未缴或者少缴税款的，税务机关在三年内可以追征税款、滞纳金；有特殊情况的，追征期可以延长到五年。"
     methods := [.literal]
     conclusion := "可以延长不等于已经延长，只有延长区间还需核定是否行使延长权。"
     scopeNote := "只问税款与滞纳金追征的期限。金额和日序适用既有失误模型。"
     externalFacts := ["累计数额、起算日、三年与五年法定末日、追征日及延长事实。"] },
   fun fen dates extended => match TaxRecovery.classify fen dates with
    | none => .undetermined
    | some .ordinary => .established
    | some .extensionEligible => extended
    | some .outside => .negated⟩

theorem extension_matters (a : Nat) (d : TaxRecovery.Dates) :
    mistake.expected a d .established ≠ mistake.expected a d .negated ↔
      d.startDay < d.endThreeYears ∧ d.endThreeYears < d.endFiveYears ∧
      d.endThreeYears < d.reviewDay ∧ d.reviewDay ≤ d.endFiveYears ∧
      TaxRecovery.extensionThresholdFen ≤ a := by
  rw [← TaxRecovery.extension_iff]
  cases h : TaxRecovery.classify a d with
  | none => simp [mistake, h]
  | some w => cases w <;> simp [mistake, h]

theorem invalid_or_unconfirmed (a : Nat) (d : TaxRecovery.Dates) (e : FactStatus) :
    mistake.expected a d e = .undetermined ↔
      TaxRecovery.classify a d = none ∨
      TaxRecovery.classify a d = some .extensionEligible ∧ e = .undetermined := by
  cases h : TaxRecovery.classify a d with
  | none => simp [mistake, h]
  | some w => cases w <;> simp [mistake, h]

/-- 对任意核定日序，三年末日前后与五年末日前后分别检验延长决定的作用。
相邻测试日须落在相应区间，故要求两个末日间至少隔一天。 -/
theorem extension_days (s t u a : Nat) (e : FactStatus) (hs : s < t) (hu : t + 1 < u)
    (ha : TaxRecovery.extensionThresholdFen ≤ a) :
    mistake.expected a ⟨s,t,u,t-1⟩ e = .established ∧
    mistake.expected a ⟨s,t,u,t⟩ e = .established ∧
    mistake.expected a ⟨s,t,u,t+1⟩ e = e ∧
    mistake.expected a ⟨s,t,u,u-1⟩ e = e ∧
    mistake.expected a ⟨s,t,u,u⟩ e = e ∧
    mistake.expected a ⟨s,t,u,u+1⟩ e = .negated := by
  have ordinary (r : Nat) (lo : s ≤ r) (hi : r ≤ t) :
      TaxRecovery.classify a ⟨s,t,u,r⟩ = some .ordinary :=
    (TaxRecovery.ordinary_iff _ _).mpr
      ⟨by unfold TaxRecovery.extensionThresholdFen at ha; omega, lo, hs, by simp; omega, hi⟩
  have extra (r : Nat) (lo : t < r) (hi : r ≤ u) :
      TaxRecovery.classify a ⟨s,t,u,r⟩ = some .extensionEligible :=
    (TaxRecovery.extension_iff _ _).mpr ⟨hs, by simp; omega, lo, hi, ha⟩
  have late : TaxRecovery.classify a ⟨s,t,u,u+1⟩ = some .outside :=
    (TaxRecovery.outside_iff _ _).mpr
      ⟨by unfold TaxRecovery.extensionThresholdFen at ha; omega, hs,
       by simp; omega, by simp; omega, .inl (by simp)⟩
  simp [mistake, ordinary (t-1) (by omega) (by omega), ordinary t (by omega) (by omega),
    extra (t+1) (by omega) (by omega), extra (u-1) (by omega) (by omega),
    extra u (by omega) (by omega), late]

theorem extension_fen (d : TaxRecovery.Dates) (e : FactStatus)
    (hs : d.startDay < d.endThreeYears) (ht : d.endThreeYears < d.endFiveYears)
    (lo : d.endThreeYears < d.reviewDay) (hi : d.reviewDay ≤ d.endFiveYears) :
    mistake.expected 9_999_999 d e = .negated ∧
    mistake.expected 10_000_000 d e = e ∧ mistake.expected 10_000_001 d e = e := by
  obtain ⟨below, atLimit⟩ := TaxRecovery.one_fen_boundary d hs ht lo hi
  have above := (TaxRecovery.extension_iff 10_000_001 d).mpr ⟨hs, ht, lo, hi, by decide⟩
  simp [mistake, below, atLimit, above]

/-- 仅作第3款已认定的案件性质分类，不判定违法行为成立。 -/
@[legal_model, legal_non_action] inductive Finding where
  | evasion | resistance | fraud
  deriving DecidableEq, Repr

@[legal_model] def findings : LegalModel (List Finding) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 52 "3"
         "对偷税、抗税、骗税的"
     methods := [.literal]
     conclusion := "逐项核对前款期限例外的三类定性。"
     scopeNote := "不扩至一般失误。" },
   [.evasion, .resistance, .fraud]⟩

@[legal_model] def findingTerms : LegalModel.EnumerationMapping findings :=
  { entries := [("偷税", [.evasion]), ("抗税", [.resistance]), ("骗税", [.fraud])] }

@[legal_model] def unrestricted : LegalModel (Option Finding → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_012", "2015-04-24"⟩ 52 "3"
         "对偷税、抗税、骗税的，税务机关追征其未缴或者少缴的税款、滞纳金或者所骗取的税款，不受前款规定期限的限制。"
     methods := [.literal]
     conclusion := "须有列明定性且追征标的属于该案所列税款、滞纳金或者所骗取的税款。"
     scopeNote := "只排除前款期限，不推导处罚期限。"
     externalFacts := ["定性未定或非列举案件填空，另核该笔追征标的关联。"] },
   fun finding linked => match finding with
    | none => .undetermined
    | some c => if findings.expected.contains c then linked else .undetermined⟩

theorem beyond_five (a : Nat) (d : TaxRecovery.Dates) (e : FactStatus) (c : Finding)
    (ha : 0 < a) (hs : d.startDay < d.endThreeYears)
    (ht : d.endThreeYears < d.endFiveYears) (hl : d.endFiveYears < d.reviewDay) :
    mistake.expected a d e = .negated ∧
    unrestricted.expected (some c) .established = .established := by
  have h := (TaxRecovery.outside_iff a d).mpr ⟨ha, hs, ht, by omega, .inl hl⟩
  constructor
  · simp [mistake, h]
  · cases c <;> decide

theorem finding_required (l : FactStatus) (c : Finding) :
    unrestricted.expected none l = .undetermined ∧
    (unrestricted.expected (some c) l = .established ↔ l = .established) := by
  cases c <;> cases l <;> decide

-- 分别核对主条号与各项、各款的支持条号，防止跨条误引。
example :
    [grounds.reading, approval.reading, preservation.reading, release.reading,
     compensation.reading, capacities.reading, enforcement.reading, refund.reading,
     authorityError.reading, mistake.reading, findings.reading, unrestricted.reading].map
      (fun r => r.source.provision.article) =
    [35, 38, 38, 38, 39, 40, 40, 51, 52, 52, 52, 52] := by decide

example :
    [grounds.reading, approval.reading, preservation.reading, enforcement.reading].map
      (fun r => r.supporting.map fun s => s.source.provision.article) =
    [[35, 35, 35, 35, 35, 35], [40], [38], [40]] := by decide

end CnLaw.Semantics.TaxCollection.Procedure

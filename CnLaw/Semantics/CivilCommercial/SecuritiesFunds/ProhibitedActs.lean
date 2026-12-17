import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.VotingThreshold

/-!
# 基金财产的禁止投资与活动、关联交易程序

《中华人民共和国证券投资基金法》（2015 年修正，`cn_03_018`，2015 年 4 月 24 日施行）
第 73 条，《公开募集证券投资基金运作管理办法》（证监会令第 104 号，2014 年 8 月 8 日施行）
第 32 条第 1 款、第 33 条。
官方来源：国家法律法规数据库 / 中国证监会规章库 https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml

第 73 条第 1 款列举基金财产不得用于的投资或者活动；第 2 款规定运用基金财产
买卖管理人、托管人及其控股股东、实际控制人或者与其有其他重大利害关系的公司
发行或承销期内承销的证券，或者从事其他重大关联交易的，应当遵循持有人利益优先
原则，防范利益冲突，符合证监会规定，并履行信息披露义务。
办法第 33 条进一步要求事先取得托管人同意并披露，重大关联交易提交董事会审议并
经三分之二以上独立董事通过，董事会至少每半年审查一次。
本模块只核对可以客观记录的行为类型和程序事实，不判断“重大利害关系”“重大关联交易”
的认定标准；程序核验对独立董事总人数为零或赞成人数超过总人数的非法表决输入一律
fail-closed 返回 `none`。
-/
namespace CnLaw.Semantics.SecuritiesFunds.ProhibitedActs

open CnLaw CnLaw.Interpretation

/-! ## 法源 -/

@[legal_source] def fundLawArt73p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 73, "1"⟩
  quotation := "基金财产不得用于下列投资或者活动：（一）承销证券；（二）违反规定向他人贷款或者提供担保；（三）从事承担无限责任的投资；（四）买卖其他基金份额，但是国务院证券监督管理机构另有规定的除外；（五）向基金管理人、基金托管人出资；（六）从事内幕交易、操纵证券交易价格及其他不正当的证券交易活动；（七）法律、行政法规和国务院证券监督管理机构规定禁止的其他活动。"

@[legal_source] def fundLawArt73p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 73, "2"⟩
  quotation := "运用基金财产买卖基金管理人、基金托管人及其控股股东、实际控制人或者与其有其他重大利害关系的公司发行的证券或承销期内承销的证券，或者从事其他重大关联交易的，应当遵循基金份额持有人利益优先的原则，防范利益冲突，符合国务院证券监督管理机构的规定，并履行信息披露义务。"

@[legal_source] def measuresArt32p1 : LawSource.SourceText where
  provision := ⟨.pending "public_fund_operation_measures" "公开募集证券投资基金运作管理办法",
    "2014-08-08", ArticleId.ordinary 32, "1"⟩
  quotation := "基金管理人运用基金财产进行证券投资，不得有下列情形：（一）一只基金持有一家公司发行的证券，其市值超过基金资产净值的百分之十；（二）同一基金管理人管理的全部基金持有一家公司发行的证券，超过该证券的百分之十；（三）基金财产参与股票发行申购，单只基金所申报的金额超过该基金的总资产，单只基金所申报的股票数量超过拟发行股票公司本次发行股票的总量；（四）一只基金持有其他基金（不含货币市场基金），其市值超过基金资产净值的百分之十，但基金中基金除外；（五）基金中基金持有其他单只基金，其市值超过基金资产净值的百分之二十，或者投资于其他基金中基金；（六）基金总资产超过基金净资产的百分之一百四十；（七）违反基金合同关于投资范围、投资策略和投资比例等约定；（八）中国证监会规定禁止的其他情形。"

@[legal_source] def measuresArt33 : LawSource.SourceText where
  provision := ⟨.pending "public_fund_operation_measures" "公开募集证券投资基金运作管理办法",
    "2014-08-08", ArticleId.ordinary 33, "1"⟩
  quotation := "基金管理人运用基金财产买卖基金管理人、基金托管人及其控股股东、实际控制人或者与其有重大利害关系的公司发行的证券或者承销期内承销的证券，或者从事其他重大关联交易的，应当符合基金的投资目标和投资策略，遵循持有人利益优先原则，防范利益冲突，建立健全内部审批机制和评估机制，按照市场公平合理价格执行。相关交易必须事先得到基金托管人的同意，并按法律法规予以披露。重大关联交易应提交基金管理人董事会审议，并经过三分之二以上的独立董事通过。基金管理人董事会应至少每半年对关联交易事项进行审查。"

/-! ## 第 73 条第 1 款：基金财产禁止投资与活动 -/

/-- 第 73 条第 1 款明文列举的七类投资或者活动。 -/
@[legal_model, legal_non_action] inductive ProhibitedKind where
  /-- 第（一）项：承销证券 -/
  | underwriting
  /-- 第（二）项：向他人贷款或者提供担保（是否“违反规定”由外部事实单独输入） -/
  | lendingOrGuarantee
  /-- 第（三）项：从事承担无限责任的投资 -/
  | unlimitedLiability
  /-- 第（四）项：买卖其他基金份额 -/
  | otherFundUnits
  /-- 第（五）项：向基金管理人、基金托管人出资 -/
  | investInManagerOrCustodian
  /-- 第（六）项：内幕交易、操纵证券交易价格及其他不正当的证券交易活动 -/
  | insiderOrManipulation
  /-- 第（七）项：法律、行政法规和证监会规定禁止的其他活动 -/
  | otherProhibited
  deriving DecidableEq, Repr

@[legal_model] def prohibitedKinds : LegalModel (List ProhibitedKind) :=
  LegalModel.mk
    { source := fundLawArt73p1
      methods := [.literal]
      conclusion := "《证券投资基金法》第 73 条第 1 款列明七类基金财产不得用于的投资或者活动，其中第（二）项以“违反规定”为前提，第（四）项附“国务院证券监督管理机构另有规定的除外”，第（七）项为法定兜底条款。"
      scopeNote := "仅登记本款明列的七类投资或活动枚举，不自行扩充或确定第（七）项兜底范围。"
      externalFacts := ["具体基金财产运用行为所属的法定类别。"] }
    [ .underwriting, .lendingOrGuarantee, .unlimitedLiability, .otherFundUnits
    , .investInManagerOrCustodian, .insiderOrManipulation, .otherProhibited ]

@[legal_model] def prohibitedKindMapping : LegalModel.EnumerationMapping prohibitedKinds where
  entries :=
    [ ("承销证券", [.underwriting])
    , ("向他人贷款或者提供担保", [.lendingOrGuarantee])
    , ("从事承担无限责任的投资", [.unlimitedLiability])
    , ("买卖其他基金份额", [.otherFundUnits])
    , ("向基金管理人、基金托管人出资", [.investInManagerOrCustodian])
    , ("从事内幕交易、操纵证券交易价格及其他不正当的证券交易活动", [.insiderOrManipulation])
    , ("法律、行政法规和国务院证券监督管理机构规定禁止的其他活动", [.otherProhibited]) ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 一笔运用基金财产的行为。 -/
@[legal_model] structure FundUse where
  kind : ProhibitedKind
  /-- 第（二）项中，贷款或担保是否“违反规定” -/
  violatesRules : Bool
  /-- 第（四）项中，证监会是否另有规定允许买卖其他基金份额 -/
  csrcAllowsOtherFunds : Bool
  deriving DecidableEq

@[legal_auxiliary "对第 73 条第 1 款禁止清单核验结果的技术状态分类，区分落入禁止情形与未落入本款所列禁止情形。"]
inductive UseStatus where
  | prohibited
  | notListedAsProhibited
  deriving DecidableEq

/-- 第 73 条第 1 款。第（二）项以“违反规定”为条件；第（四）项有“另有规定的除外”。 -/
@[legal_model] def useStatus (u : FundUse) : UseStatus :=
  match u.kind with
  | .lendingOrGuarantee => if u.violatesRules then .prohibited else .notListedAsProhibited
  | .otherFundUnits => if u.csrcAllowsOtherFunds then .notListedAsProhibited else .prohibited
  | _ => .prohibited

@[legal_model] def prohibitedUseBinding : LegalModel (FundUse → UseStatus) :=
  LegalModel.mk
    { source := fundLawArt73p1
      methods := [.literal]
      conclusion := "第（一）（三）（五）（六）（七）项直接落入禁止情形；第（二）项仅在违反规定时禁止；第（四）项仅在国务院证券监督管理机构未另有规定时禁止。"
      scopeNote := "仅判断行为是否落入第 73 条第 1 款禁止清单，不判断合法性与第 129、130 条行政处罚裁量。"
      externalFacts := ["行为类别、贷款或担保是否违反规定、国务院证券监督管理机构是否就买卖其他基金份额另有规定。"] }
    useStatus

theorem lending_prohibited_iff (u : FundUse) (hk : u.kind = .lendingOrGuarantee) :
    useStatus u = .prohibited ↔ u.violatesRules = true := by
  cases hv : u.violatesRules <;> simp [useStatus, hk, hv]

theorem other_funds_exception_iff (u : FundUse) (hk : u.kind = .otherFundUnits) :
    useStatus u = .notListedAsProhibited ↔ u.csrcAllowsOtherFunds = true := by
  cases hv : u.csrcAllowsOtherFunds <;> simp [useStatus, hk, hv]

theorem unconditional_items (u : FundUse)
    (h : u.kind = .underwriting ∨ u.kind = .unlimitedLiability ∨
      u.kind = .investInManagerOrCustodian ∨ u.kind = .insiderOrManipulation ∨
      u.kind = .otherProhibited) :
    useStatus u = .prohibited := by
  rcases h with h | h | h | h | h <;> simp [useStatus, h]

/-! ## 第 73 条第 1 款第（四）项与办法第 32 条第 1 款第（四）项的多解释对照 -/

/-- 办法第 32 条第 1 款第（四）项允许一只基金在净值百分之十以内持有其他基金
（不含货币市场基金），并允许基金中基金持有其他基金。基金法第 73 条第 1 款
第（四）项禁止买卖其他基金份额，但证监会另有规定的除外。若把办法的允许
读作该除外规定，则限额内持有其他基金不属于禁止情形；若不这样读，则仍属禁止。
两种读法分别建模，分歧留给复核。 -/
@[legal_model] def otherFundsByMeasuresAsException (withinMeasuresLimit : Bool) (u : FundUse) :
    UseStatus :=
  if u.kind = .otherFundUnits && withinMeasuresLimit then .notListedAsProhibited else useStatus u

@[legal_model] def otherFundsLiteral (u : FundUse) : UseStatus := useStatus u

@[legal_model] def otherFundsReadingBinding :
    LegalModel ((Bool → FundUse → UseStatus) × (FundUse → UseStatus)) :=
  LegalModel.mk
    { source := fundLawArt73p1
      methods := [.literal, .systematic]
      supporting :=
        [ ⟨measuresArt32p1, .companionNorm, "《公开募集证券投资基金运作管理办法》第 32 条第 1 款列明基金财产进行证券投资不得有的八项情形，其中第（四）项禁止一只基金持有其他基金（不含货币市场基金）市值超过基金资产净值的百分之十（基金中基金除外）；是否将限额内持有其他基金直接读作基金法第 73 条第 1 款第（四）项“国务院证券监督管理机构另有规定”存在两种读法。"⟩ ]
      conclusion := "并列呈现将办法第 32 条第 1 款第（四）项读作“另有规定”的体系读法与未将其直接视为“另有规定”的字面读法，并证成二者的分歧域充要条件，不替法学复核预设采纳结论。"
      scopeNote := "仅对照两种解释在限额内持有其他基金份额上的分歧，不裁断跨层级规范效力或具体监管口径。"
      externalFacts := ["持有其他基金份额是否满足办法第 32 条第 1 款第（四）项限额要求，以及证监会是否另有专门允许规定。"] }
    (otherFundsByMeasuresAsException, otherFundsLiteral)

theorem readings_agree_when_csrc_allows (u : FundUse) (w : Bool)
    (hk : u.kind = .otherFundUnits) (ha : u.csrcAllowsOtherFunds = true) :
    otherFundsByMeasuresAsException w u = otherFundsLiteral u := by
  simp [otherFundsByMeasuresAsException, otherFundsLiteral, useStatus, hk, ha]

/-- 两读法产生分歧的精确全称充要域：仅当行为属于买卖其他基金份额、证监会未另有专门规定、
且满足办法第 32 条第 1 款第（四）项限额时，两种读法得出不同结论。 -/
theorem readings_disagree_iff (w : Bool) (u : FundUse) :
    otherFundsByMeasuresAsException w u ≠ otherFundsLiteral u ↔
      u.kind = .otherFundUnits ∧ u.csrcAllowsOtherFunds = false ∧ w = true := by
  cases hk : u.kind <;> cases ha : u.csrcAllowsOtherFunds <;> cases w <;>
    simp [otherFundsByMeasuresAsException, otherFundsLiteral, useStatus, hk, ha]

theorem readings_disagree_witness :
    Interpretation.DisagreeOn
      (fun x : Bool × FundUse => x.2.kind = .otherFundUnits ∧ x.2.csrcAllowsOtherFunds = false)
      (fun x => otherFundsByMeasuresAsException x.1 x.2 = .notListedAsProhibited)
      (fun x => otherFundsLiteral x.2 = .notListedAsProhibited) := by
  refine ⟨(true, ⟨.otherFundUnits, false, false⟩), ?_, Or.inl ⟨?_, ?_⟩⟩ <;> decide

/-! ## 办法第 33 条与基金法第 73 条第 2 款：关联交易程序核验 -/

/-- 关联交易的程序事实。 -/
@[legal_model] structure RelatedPartyFacts where
  /-- 事先取得基金托管人同意 -/
  custodianConsentBefore : Bool
  /-- 按规定披露 -/
  disclosed : Bool
  /-- 是否属于重大关联交易 -/
  major : Bool
  /-- 提交基金管理人董事会审议 -/
  boardReviewed : Bool
  /-- 赞成的独立董事人数 -/
  independentFor : Nat
  /-- 独立董事总人数 -/
  independentTotal : Nat
  deriving DecidableEq

/-- 三分之二以上独立董事通过：复用 `CnLaw.VotingThreshold.atLeastTwoThirds`
进行整数交叉相乘比较（含本数），并 fail-closed 要求独立董事总人数大于零且
赞成人数不超过独立董事总人数。 -/
@[legal_model] def twoThirdsIndependents (f : RelatedPartyFacts) : Bool :=
  decide (0 < f.independentTotal ∧ f.independentFor ≤ f.independentTotal) &&
    CnLaw.VotingThreshold.atLeastTwoThirds.meets f.independentFor f.independentTotal

/-- 办法第 33 条的程序核对。独立董事总人数为零或赞成人数超过总人数时，无论是否属于重大关联交易，
一律 fail-closed 返回 `none`；在输入合法的前提下，非重大关联交易要求事前取得托管人同意并披露，
重大关联交易另须董事会审议并经三分之二以上独立董事通过。 -/
@[legal_model] def relatedPartyProcedureOk (f : RelatedPartyFacts) : Option Bool :=
  if f.independentTotal = 0 || f.independentTotal < f.independentFor then none
  else if !f.custodianConsentBefore || !f.disclosed then some false
  else if !f.major then some true
  else some (f.boardReviewed && twoThirdsIndependents f)

@[legal_model] def relatedPartyProcedureBinding :
    LegalModel ((RelatedPartyFacts → Bool) × (RelatedPartyFacts → Option Bool)) :=
  LegalModel.mk
    { source := measuresArt33
      methods := [.literal, .systematic]
      supporting :=
        [ ⟨fundLawArt73p2, .relatedProvision, "《证券投资基金法》第 73 条第 2 款确立关联交易须遵循持有人利益优先原则、防范利益冲突、符合证监会规定并履行信息披露义务的上位要求。"⟩ ]
      conclusion := "相关关联交易须事先取得基金托管人同意并按规定披露；属于重大关联交易的，还须提交基金管理人董事会审议并经三分之二以上独立董事通过（含本数）；独立董事总人数为零或赞成人数超过总人数的非法表决输入一律 fail-closed 返回 none。"
      scopeNote := "仅核验可客观记录的事前托管人同意、信息披露与重大关联交易董事会及独立董事表决程序；不判断重大利害关系认定、持有人利益优先、防范利益冲突或每半年定期审查义务。"
      assumptions := ["“三分之二以上”含本数，复用通用表决内核 `CnLaw.VotingThreshold.atLeastTwoThirds` 采用整数交叉相乘，并要求独立董事总人数大于零且赞成人数不超过总人数。"]
      externalFacts := ["是否事先取得基金托管人同意、是否按规定披露、是否属于重大关联交易、是否提交董事会审议、赞成与总计独立董事人数。"] }
    (twoThirdsIndependents, relatedPartyProcedureOk)

theorem relatedPartyProcedureOk_none_iff (f : RelatedPartyFacts) :
    relatedPartyProcedureOk f = none ↔
      f.independentTotal = 0 ∨ f.independentTotal < f.independentFor := by
  unfold relatedPartyProcedureOk
  by_cases hz : f.independentTotal = 0 <;> by_cases hgt : f.independentTotal < f.independentFor
  · simp [hz]
  · simp [hz]
  · simp [hz, hgt]
  · cases f.custodianConsentBefore <;> cases f.disclosed <;> cases f.major <;>
      simp [hz, hgt]

theorem relatedPartyProcedureOk_none_of_zero_total (f : RelatedPartyFacts)
    (hz : f.independentTotal = 0) :
    relatedPartyProcedureOk f = none := by
  rw [relatedPartyProcedureOk_none_iff]
  exact Or.inl hz

theorem relatedPartyProcedureOk_none_of_gt (f : RelatedPartyFacts)
    (hgt : f.independentTotal < f.independentFor) :
    relatedPartyProcedureOk f = none := by
  rw [relatedPartyProcedureOk_none_iff]
  exact Or.inr hgt

theorem relatedPartyProcedureOk_some_true_iff (f : RelatedPartyFacts) :
    relatedPartyProcedureOk f = some true ↔
      0 < f.independentTotal ∧
      f.independentFor ≤ f.independentTotal ∧
      f.custodianConsentBefore = true ∧
      f.disclosed = true ∧
      (f.major = false ∨ (f.boardReviewed = true ∧ twoThirdsIndependents f = true)) := by
  unfold relatedPartyProcedureOk
  by_cases hz : f.independentTotal = 0
  · simp [hz]
  · by_cases hgt : f.independentTotal < f.independentFor
    · simp [hz, hgt]; omega
    · by_cases h23 : twoThirdsIndependents f = true <;>
        cases f.custodianConsentBefore <;> cases f.disclosed <;>
        cases f.major <;> cases f.boardReviewed <;>
        simp [hz, hgt, h23] <;> omega

/-- 关联交易程序核验不通过（`some false`）的充要条件：表决基数输入合法，
且事前托管人同意、信息披露、或重大关联交易下的董事会审议与独立董事三分之二以上通过四项程序要件至少缺少一项。 -/
theorem relatedPartyProcedureOk_some_false_iff (f : RelatedPartyFacts) :
    relatedPartyProcedureOk f = some false ↔
      0 < f.independentTotal ∧
      f.independentFor ≤ f.independentTotal ∧
      (f.custodianConsentBefore = false ∨
        f.disclosed = false ∨
        (f.major = true ∧ (f.boardReviewed = false ∨ twoThirdsIndependents f = false))) := by
  unfold relatedPartyProcedureOk
  by_cases hz : f.independentTotal = 0
  · simp [hz]
  · by_cases hgt : f.independentTotal < f.independentFor
    · simp [hz, hgt]; omega
    · by_cases h23 : twoThirdsIndependents f = true <;>
        cases f.custodianConsentBefore <;> cases f.disclosed <;>
        cases f.major <;> cases f.boardReviewed <;>
        simp [hz, hgt, h23] <;> omega

theorem related_requires_prior_consent (f : RelatedPartyFacts)
    (ht : 0 < f.independentTotal) (hle : f.independentFor ≤ f.independentTotal)
    (h : f.custodianConsentBefore = false) :
    relatedPartyProcedureOk f = some false := by
  rw [relatedPartyProcedureOk_some_false_iff]
  exact ⟨ht, hle, Or.inl h⟩

theorem related_requires_disclosure (f : RelatedPartyFacts)
    (ht : 0 < f.independentTotal) (hle : f.independentFor ≤ f.independentTotal)
    (h : f.disclosed = false) :
    relatedPartyProcedureOk f = some false := by
  rw [relatedPartyProcedureOk_some_false_iff]
  exact ⟨ht, hle, Or.inr (Or.inl h)⟩

theorem major_requires_board (f : RelatedPartyFacts)
    (ht : 0 < f.independentTotal) (hle : f.independentFor ≤ f.independentTotal)
    (hm : f.major = true) (hb : f.boardReviewed = false) :
    relatedPartyProcedureOk f = some false := by
  rw [relatedPartyProcedureOk_some_false_iff]
  exact ⟨ht, hle, Or.inr (Or.inr ⟨hm, Or.inl hb⟩)⟩

theorem nonmajor_iff (f : RelatedPartyFacts)
    (ht : 0 < f.independentTotal) (hle : f.independentFor ≤ f.independentTotal)
    (hm : f.major = false) :
    relatedPartyProcedureOk f = some true ↔
      f.custodianConsentBefore = true ∧ f.disclosed = true := by
  rw [relatedPartyProcedureOk_some_true_iff]
  simp [ht, hle, hm]

theorem two_thirds_boundary :
    twoThirdsIndependents ⟨true, true, true, true, 2, 3⟩ = true ∧
    twoThirdsIndependents ⟨true, true, true, true, 3, 5⟩ = false ∧
    twoThirdsIndependents ⟨true, true, true, true, 4, 6⟩ = true ∧
    twoThirdsIndependents ⟨true, true, true, true, 0, 0⟩ = false ∧
    twoThirdsIndependents ⟨true, true, true, true, 10, 3⟩ = false := by decide

/-- 独立董事表决全称充要条件：总人数须为正、赞成人数不超过总人数，且满足三分之二以上交叉相乘门槛。 -/
theorem twoThirdsIndependents_iff (f : RelatedPartyFacts) :
    twoThirdsIndependents f = true ↔
      0 < f.independentTotal ∧
      f.independentFor ≤ f.independentTotal ∧
      f.independentTotal * 2 ≤ f.independentFor * 3 := by
  unfold twoThirdsIndependents CnLaw.VotingThreshold.atLeastTwoThirds
    CnLaw.VotingThreshold.RatioThreshold.meets
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- 越界负例（全称定理）：赞成人数大于独立董事总人数时，一律 fail-closed 判为不通过。 -/
theorem twoThirdsIndependents_false_of_gt (f : RelatedPartyFacts)
    (hgt : f.independentTotal < f.independentFor) :
    twoThirdsIndependents f = false := by
  unfold twoThirdsIndependents
  have hnot : ¬ (0 < f.independentTotal ∧ f.independentFor ≤ f.independentTotal) := by omega
  simp [hnot]

/-- 零分母负例（全称定理）：独立董事总人数为零时，一律不通过。 -/
theorem twoThirdsIndependents_false_of_zero_total (f : RelatedPartyFacts)
    (hz : f.independentTotal = 0) :
    twoThirdsIndependents f = false := by
  unfold twoThirdsIndependents
  simp [hz]

/-- 与仓库通用表决内核 `CnLaw.VotingThreshold.evaluateVote` 的精确等价定理。 -/
theorem twoThirdsIndependents_eq_evaluateVote (f : RelatedPartyFacts) :
    twoThirdsIndependents f = true ↔
      CnLaw.VotingThreshold.evaluateVote
        ⟨none, CnLaw.VotingThreshold.atLeastTwoThirds, .totalEligible, 1, 0⟩
        ⟨f.independentTotal, 0, f.independentTotal, f.independentFor⟩ = some .approved := by
  rw [CnLaw.VotingThreshold.evaluateVote_approved_iff, twoThirdsIndependents_iff]
  simp [CnLaw.VotingThreshold.VoteRule.valid, CnLaw.VotingThreshold.RatioThreshold.valid,
    CnLaw.VotingThreshold.atLeastTwoThirds, CnLaw.VotingThreshold.Tally.valid,
    CnLaw.VotingThreshold.Tally.eligibleTotal, CnLaw.VotingThreshold.VoteRule.hasQuorum,
    CnLaw.VotingThreshold.VoteRule.hasApproval, CnLaw.VotingThreshold.RatioThreshold.meets]
  erw [decide_eq_true_eq]
  constructor <;> intro h <;> omega

example : useStatus ⟨.underwriting, false, false⟩ = .prohibited := by decide
example : useStatus ⟨.lendingOrGuarantee, false, false⟩ = .notListedAsProhibited := by decide
example : useStatus ⟨.otherFundUnits, false, true⟩ = .notListedAsProhibited := by decide
example : relatedPartyProcedureOk ⟨true, true, false, false, 0, 3⟩ = some true := by decide
example : relatedPartyProcedureOk ⟨true, true, false, false, 10, 3⟩ = none := by decide
example : relatedPartyProcedureOk ⟨true, true, false, false, 0, 0⟩ = none := by decide
example : relatedPartyProcedureOk ⟨true, true, true, true, 2, 3⟩ = some true := by decide
example : relatedPartyProcedureOk ⟨true, true, true, true, 1, 3⟩ = some false := by decide
example : relatedPartyProcedureOk ⟨true, true, true, true, 10, 3⟩ = none := by decide

end CnLaw.Semantics.SecuritiesFunds.ProhibitedActs

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国消费者权益保护法实施条例》经营者的消费者保护义务

国务院令第778号，版本日期 2024-03-15，施行日期 2024-07-01。
https://www.mee.gov.cn/zcwj/gwywj/202403/t20240320_1068830.shtml

依次核对第7至22、24条的部分要件。每次核对同一经营者、同一商品或服务交易。
输出中的 `.established` 表示该款所问的违反条件或法定义务全部成立，
`.negated` 表示已有确定事实排除该条件，未核事实保持 `.undetermined`。
本模块不评价跨法转致的实施细则，也不代替个案中的法律适用判断。
-/

namespace CnLaw.Semantics.CivilCommercial.ConsumerProtection.ImplementationObligations
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定与成立之间的等价关系，供各条边界定理化简"]
theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定与被否定之间的等价关系，供各条边界定理化简"]
theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立当且仅当至少一项成立"]
theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "强 Kleene 合取被否定当且仅当至少一项被否定"]
theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "任意三值事实与确定否定合取均为否定"]
theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "有限合取末尾加入确定否定项后整体为否定"]
theorem all_append_negated : ∀ (xs : List FactStatus),
    FactStatus.all (xs ++ [.negated]) = .negated
  | [] => by simp [FactStatus.all, FactStatus.and]
  | x :: xs => by
    simp only [List.cons_append, FactStatus.all]
    rw [all_append_negated xs, and_negated_right]

-- Art 7
/-- 免费或付费提供商品、服务均须符合人身财产安全要求。输出为违反条件。 -/
@[legal_model] def freeSafetyBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 7) "2"
        "经营者向消费者提供商品或者服务（包括以奖励、赠送、试用等形式向消费者免费提供商品或者服务），应当保证商品或者服务符合保障人身、财产安全的要求。免费提供的商品或者服务存在瑕疵但不违反法律强制性规定且不影响正常使用性能的，经营者应当在提供商品或者服务前如实告知消费者。"
     methods := [.literal]
     conclusion := "经营者提供付费或免费商品、服务，但不符合人身财产安全要求时，违反条件成立。"
     scopeNote := "只核本款前两句的安全保障义务，不评价第三款经营场所设施。"
     externalFacts := ["经营者身份、提供付费或免费商品服务、符合人身财产安全要求。"] },
   fun operator paid free conforms =>
     operator.and ((paid.or free).and conforms.not)⟩

theorem free_safety_iff (operator paid free conforms : FactStatus) :
    freeSafetyBreach.expected operator paid free conforms = .established ↔
      operator = .established ∧
      (paid = .established ∨ free = .established) ∧
      conforms = .negated := by
  simp [freeSafetyBreach, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

/-- 免费瑕疵品的特别告知义务。输出为特别告知义务的违反条件。 -/
@[legal_model] def freeDefectNoticeBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 7) "2"
        "免费提供的商品或者服务存在瑕疵但不违反法律强制性规定且不影响正常使用性能的，经营者应当在提供商品或者服务前如实告知消费者。"
     methods := [.literal]
     conclusion := "免费、存在瑕疵、不违反强制性规定、不影响正常使用性能而未事先如实告知时，违反条件成立。"
     scopeNote := "仅核免费瑕疵品的告知句；违反强制性规定或影响使用性能时，本句不适用，但其他安全保障义务仍另查。"
     externalFacts := ["是否免费提供、是否存在瑕疵、是否违反法律强制性规定、是否影响正常使用性能、提供前是否如实告知。"] },
   fun free defect violatesMandatory affectsNormalUse informedBefore =>
     free.and (defect.and ((violatesMandatory.not.and affectsNormalUse.not).and
       informedBefore.not))⟩

theorem free_defect_notice_iff
    (free defect violatesMandatory affectsNormalUse informedBefore : FactStatus) :
    freeDefectNoticeBreach.expected free defect violatesMandatory affectsNormalUse informedBefore =
        .established ↔
      free = .established ∧ defect = .established ∧
      violatesMandatory = .negated ∧ affectsNormalUse = .negated ∧
      informedBefore = .negated := by
  simp [freeDefectNoticeBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_assoc]

theorem free_defect_conditions_exclude_notice
    (free : FactStatus) (informedBefore : FactStatus) :
    freeDefectNoticeBreach.expected free .established .established .negated informedBefore =
        .negated ∧
    freeDefectNoticeBreach.expected free .established .negated .established informedBefore =
        .negated ∧
    freeDefectNoticeBreach.expected .established .undetermined .negated .negated .negated =
        .undetermined := by
  cases free <;> cases informedBefore <;> decide

-- Art 8
/-- 发现可能致害缺陷时，第一项给出义务触发，第二项给出未及时采取措施的违反条件。 -/
@[legal_model] def defectMeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 8) "2"
        "经营者发现其提供的商品或者服务可能存在缺陷，有危及人身、财产安全危险的，应当依照消费者权益保护法第十九条的规定及时采取相关措施。采取召回措施的，生产或者进口商品的经营者应当制定召回计划，发布召回信息，明确告知消费者享有的相关权利，保存完整的召回记录，并承担消费者因商品被召回所支出的必要费用。商品销售、租赁、修理、零部件生产供应、受委托生产等相关经营者应当依法履行召回相关协助和配合义务。"
     methods := [.literal, .systematic]
     conclusion := "第一项为发现可能致害缺陷的义务触发；第二项为触发后未及时采取措施的违反条件。"
     scopeNote := "只核发现后的及时措施义务，不代替消费者权益保护法第十九条列举的全部措施；免费商品同样适用。"
     externalFacts := ["经营者身份、发现可能致害缺陷、已及时采取相关措施。"] },
   fun operator discovered tookMeasures =>
     let trigger := operator.and discovered
     (trigger, trigger.and tookMeasures.not)⟩

theorem defect_measures_iff (operator discovered tookMeasures : FactStatus) :
    (defectMeasures.expected operator discovered tookMeasures).1 = .established ↔
      operator = .established ∧ discovered = .established := by
  simp [defectMeasures, FactStatus.and_eq_established_iff]

theorem defect_measures_breach_iff (operator discovered tookMeasures : FactStatus) :
    (defectMeasures.expected operator discovered tookMeasures).2 = .established ↔
      operator = .established ∧ discovered = .established ∧ tookMeasures = .negated := by
  simp [defectMeasures, FactStatus.and_eq_established_iff, not_eq_established_iff, and_assoc]

/-- 生产者或进口商采取召回时的五项义务。第一项为触发，第二项为全部义务落实。 -/
@[legal_model] def recallDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 8) "2"
        "采取召回措施的，生产或者进口商品的经营者应当制定召回计划，发布召回信息，明确告知消费者享有的相关权利，保存完整的召回记录，并承担消费者因商品被召回所支出的必要费用。"
     methods := [.literal]
     conclusion := "第一项为召回义务触发；第二项要求计划、发布信息、告知权利、完整记录和承担必要费用五项同时成立。"
     scopeNote := "只核生产者或进口商的召回义务，不核销售等经营者的协助配合义务。"
     externalFacts := ["生产者或进口商身份、采取召回措施、制定召回计划、发布召回信息、告知权利、保存完整记录、承担消费者必要费用。"] },
   fun producer recalled plan publish informRights records costs =>
     let trigger := producer.and recalled
     (trigger, trigger.and (FactStatus.all [plan, publish, informRights, records, costs]))⟩

theorem recall_trigger_iff (producer recalled plan publish informRights records costs : FactStatus) :
    (recallDuties.expected producer recalled plan publish informRights records costs).1 =
        .established ↔
      producer = .established ∧ recalled = .established := by
  simp [recallDuties, FactStatus.and_eq_established_iff]

theorem recall_duties_iff
    (producer recalled plan publish informRights records costs : FactStatus) :
    (recallDuties.expected producer recalled plan publish informRights records costs).2 =
        .established ↔
      producer = .established ∧ recalled = .established ∧ plan = .established ∧
      publish = .established ∧ informRights = .established ∧ records = .established ∧
      costs = .established := by
  simp [recallDuties, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff, and_assoc]

theorem recall_missing_costs_not_compliant
    (producer recalled plan publish informRights records : FactStatus) :
    (recallDuties.expected producer recalled plan publish informRights records .negated).2 =
        .negated := by
  have hneg : FactStatus.all [plan, publish, informRights, records, .negated] = .negated := by
    simpa using all_append_negated [plan, publish, informRights, records]
  simp only [recallDuties, hneg]
  cases producer <;> cases recalled <;> simp [FactStatus.and]

/-- 销售、租赁、修理、零部件供应、受委托生产等主体的协助配合义务。输出为违反条件。 -/
@[legal_model] def recallAssistBreach : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 8) "2"
        "商品销售、租赁、修理、零部件生产供应、受委托生产等相关经营者应当依法履行召回相关协助和配合义务。"
     methods := [.literal, .systematic]
     conclusion := "属于所列相关经营者而未依法履行协助配合义务时，违反条件成立。"
     scopeNote := "所列六类身份由外部事实核定，同一主体可能兼具多类身份。"
     externalFacts := ["属于销售、租赁、修理、零部件生产供应、受委托生产等相关经营者、已依法履行协助配合义务。"] },
   fun related assists => related.and assists.not⟩

theorem recall_assist_iff (related assists : FactStatus) :
    recallAssistBreach.expected related assists = .established ↔
      related = .established ∧ assists = .negated := by
  simp [recallAssistBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

-- Art 9
/-- 真实、全面、通俗易懂且不得虚假或引人误解宣传。输出为违反条件。 -/
@[legal_model] def advertisingBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 9) "1"
        "经营者应当采用通俗易懂的方式，真实、全面地向消费者提供商品或者服务相关信息，不得通过虚构经营者资质、资格或者所获荣誉，虚构商品或者服务交易信息、经营数据，篡改、编造、隐匿用户评价等方式，进行虚假或者引人误解的宣传，欺骗、误导消费者。"
     methods := [.literal]
     conclusion := "未以通俗易懂方式提供信息、未真实全面提供信息或实施所列虚假引人误解宣传，任一成立即违反。"
     scopeNote := "将所列虚构、篡改、编造、隐匿行为合并为一个外部事实；具体行为方式另核。"
     externalFacts := ["经营者身份、采用通俗易懂方式、真实全面提供信息、未实施所列虚假或引人误解宣传。"] },
   fun operator plain truthful noProhibited =>
     operator.and ((plain.and (truthful.and noProhibited)).not)⟩

theorem advertising_breach_iff
    (operator plain truthful noProhibited : FactStatus) :
    advertisingBreach.expected operator plain truthful noProhibited = .established ↔
      operator = .established ∧
        (plain = .negated ∨ truthful = .negated ∨ noProhibited = .negated) := by
  simp [advertisingBreach, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, not_eq_established_iff]

/-- 同等交易条件下的差别定价。输出为违反条件。 -/
@[legal_model] def differentialPricingBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 9) "2"
        "经营者不得在消费者不知情的情况下，对同一商品或者服务在同等交易条件下设置不同的价格或者收费标准。"
     methods := [.literal]
     conclusion := "同一商品或服务、同等交易条件、不同价格或收费标准且消费者不知情同时成立时，违反条件成立。"
     scopeNote := "“同一商品或者服务”和“同等交易条件”分别作为外部事实核定；消费者知情时本款不成立。"
     externalFacts := ["经营者身份、同一商品或服务、同等交易条件、设置不同价格或收费标准、消费者不知情。"] },
   fun operator sameGoods sameConditions differentPrice unaware =>
     operator.and (sameGoods.and (sameConditions.and (differentPrice.and unaware)))⟩

theorem differential_pricing_iff
    (operator sameGoods sameConditions differentPrice unaware : FactStatus) :
    differentialPricingBreach.expected operator sameGoods sameConditions differentPrice unaware =
        .established ↔
      operator = .established ∧ sameGoods = .established ∧ sameConditions = .established ∧
      differentPrice = .established ∧ unaware = .established := by
  simp [differentialPricingBreach, FactStatus.and_eq_established_iff]

theorem differential_pricing_unknown_consumer_knowledge :
    differentialPricingBreach.expected .established .established .established .established .negated =
        .negated ∧
    differentialPricingBreach.expected .established .established .established .established .undetermined =
        .undetermined ∧
    differentialPricingBreach.expected .established .established .established .negated .undetermined =
        .negated := by
  decide

-- Art 10
/-- 明码标价义务。输出为违反条件。 -/
@[legal_model] def priceLabelBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 10) "1"
        "经营者应当按照国家有关规定，以显著方式标明商品的品名、价格和计价单位或者服务的项目、内容、价格和计价方法等信息，做到价签价目齐全、内容真实准确、标识清晰醒目。"
     methods := [.literal]
     conclusion := "适用本款的经营者未做到价签价目齐全、内容真实准确或标识清晰醒目，任一缺失即违反。"
     scopeNote := "三项要求分别核定，不把商品标价与计时服务标价条件合并。"
     externalFacts := ["经营者及交易适用本款、价签价目齐全、内容真实准确、标识清晰醒目。"] },
   fun operator applicable complete accurate prominent =>
     operator.and (applicable.and ((FactStatus.all [complete, accurate, prominent]).not))⟩

theorem price_label_breach_iff
    (operator applicable complete accurate prominent : FactStatus) :
    priceLabelBreach.expected operator applicable complete accurate prominent = .established ↔
      operator = .established ∧ applicable = .established ∧
        (complete = .negated ∨ accurate = .negated ∨ prominent = .negated) := by
  simp [priceLabelBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, FactStatus.all]

/-- 自动展期、自动续费的两次显著提示义务。输出为违反条件。 -/
@[legal_model] def autoRenewalBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 10) "2"
        "经营者采取自动展期、自动续费等方式提供服务的，应当在消费者接受服务前和自动展期、自动续费等日期前，以显著方式提请消费者注意。"
     methods := [.literal]
     conclusion := "采用自动展期或续费时，接受服务前或续费日期前任一次未显著提示，即违反。"
     scopeNote := "仅核自动展期、自动续费；未采用该方式的经营者不适用本款。"
     externalFacts := ["经营者身份、采用自动展期或自动续费、接受服务前已显著提示、展期或续费日期前已显著提示。"] },
   fun operator autoRenew beforeAccept beforeRenewal prominent =>
     operator.and (autoRenew.and ((FactStatus.all [beforeAccept, beforeRenewal, prominent]).not))⟩

theorem auto_renewal_breach_iff
    (operator autoRenew beforeAccept beforeRenewal prominent : FactStatus) :
    autoRenewalBreach.expected operator autoRenew beforeAccept beforeRenewal prominent = .established ↔
      operator = .established ∧ autoRenew = .established ∧
        (beforeAccept = .negated ∨ beforeRenewal = .negated ∨ prominent = .negated) := by
  simp [autoRenewalBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, FactStatus.all]

theorem auto_renewal_requires_both_notices (prominent : FactStatus) :
    autoRenewalBreach.expected .established .established .established .negated prominent = .established ∧
    autoRenewalBreach.expected .established .established .negated .established prominent = .established ∧
    autoRenewalBreach.expected .established .undetermined .negated .negated .negated = .undetermined := by
  cases prominent <;> decide

-- Art 11
/-- 第一项为强制或变相强制、限制选择权的违反条件；第二项为组合搭售未显著提示的违反条件。 -/
@[legal_model] def choiceViolation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 11) "1"
        "消费者享有自主选择商品或者服务的权利。经营者不得以暴力、胁迫、限制人身自由等方式或者利用技术手段，强制或者变相强制消费者购买商品或者接受服务，或者排除、限制消费者选择其他经营者提供的商品或者服务。经营者通过搭配、组合等方式提供商品或者服务的，应当以显著方式提请消费者注意。"
     methods := [.literal, .systematic]
     conclusion := "第一项核强制交易或限制选择其他经营者；第二项核搭配组合销售未显著提示，二者独立判断。"
     scopeNote := "第二项仅要求显著提示，不等同于当然禁止一切组合销售。"
     externalFacts := ["经营者身份、以暴力胁迫限制人身自由或技术手段强制或变相强制、排除限制选择其他经营者、采取搭配组合方式、以显著方式提示。"] },
   fun operator coercive restrictsOther combination prominentBundle =>
     (operator.and (coercive.or restrictsOther),
      operator.and (combination.and prominentBundle.not))⟩

theorem coercion_breach_iff (operator coercive restrictsOther : FactStatus) :
    (choiceViolation.expected operator coercive restrictsOther .negated .established).1 =
        .established ↔
      operator = .established ∧
        (coercive = .established ∨ restrictsOther = .established) := by
  simp [choiceViolation, FactStatus.and_eq_established_iff, or_eq_established_iff]

theorem bundle_notice_breach_iff (operator combination prominentBundle : FactStatus) :
    (choiceViolation.expected operator .negated .negated combination prominentBundle).2 =
        .established ↔
      operator = .established ∧ combination = .established ∧ prominentBundle = .negated := by
  simp [choiceViolation, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem lawful_bundle_still_notice :
    (choiceViolation.expected .established .negated .negated .established .negated).1 = .negated ∧
    (choiceViolation.expected .established .negated .negated .established .negated).2 = .established := by
  decide

-- Art 12
/-- 商业宣传、推荐、展示或告示承诺的履行。输出为违反条件。 -/
@[legal_model] def promiseBreach : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 12) "1"
        "经营者以商业宣传、产品推荐、实物展示或者通知、声明、店堂告示等方式提供商品或者服务，对商品或者服务的数量、质量、价格、售后服务、责任承担等作出承诺的，应当向购买商品或者接受服务的消费者履行其所承诺的内容。"
     methods := [.literal]
     conclusion := "经营者作出承诺但未向购买商品或接受服务的消费者履行，违反条件成立。"
     scopeNote := "承诺内容以外部事实整体核定；未作承诺时不适用本款。"
     externalFacts := ["经营者身份、通过所列方式作出承诺、已履行所承诺内容。"] },
   fun operator promised performed => operator.and (promised.and performed.not)⟩

theorem promise_breach_iff (operator promised performed : FactStatus) :
    promiseBreach.expected operator promised performed = .established ↔
      operator = .established ∧ promised = .established ∧ performed = .negated := by
  simp [promiseBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem promise_unknown_not_presumed :
    promiseBreach.expected .established .undetermined .negated = .undetermined ∧
    promiseBreach.expected .established .negated .negated = .negated := by
  decide

-- Art 13
/-- 实体经营场所显著位置标明真实名称和标记。输出为违反条件。 -/
@[legal_model] def premisesIdentityBreach : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 13) "1"
        "经营者应当在其经营场所的显著位置标明其真实名称和标记。"
     methods := [.literal]
     conclusion := "经营者未在实体经营场所显著位置标明真实名称和标记，违反条件成立。"
     scopeNote := "只核第1款实体经营场所；网络等远程渠道另按第2款判断。"
     externalFacts := ["经营者身份、已在经营场所显著位置标明真实名称和标记。"] },
   fun operator shown => operator.and shown.not⟩

theorem premises_identity_breach_iff (operator shown : FactStatus) :
    premisesIdentityBreach.expected operator shown = .established ↔
      operator = .established ∧ shown = .negated := by
  simp [premisesIdentityBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 网络、电视、电话、邮购等远程方式的双层标识与提供实际经营者信息义务。 -/
@[legal_model] def distantIdentityBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 13) "2"
        "经营者通过网络、电视、电话、邮购等方式提供商品或者服务的，应当在其首页、视频画面、语音、商品目录等处以显著方式标明或者说明其真实名称和标记。由其他经营者实际提供商品或者服务的，还应当向消费者提供该经营者的名称、经营地址、联系方式等信息。"
     methods := [.literal]
     conclusion := "远程经营者未显著标明自身真实名称标记，或者由其他经营者实际提供而未提供其名称、地址、联系方式，违反条件成立。"
     scopeNote := "第一层标识义务和实际提供者信息披露义务分别判断；提供信息的三项内容整体核定。"
     externalFacts := ["经营者身份、通过远程方式提供、已在相应页面或载体显著标明自身名称标记、由其他经营者实际提供、已提供实际经营者名称地址联系方式。"] },
   fun operator distant shown actualOther providedActual =>
     operator.and (distant.and (shown.not.or (actualOther.and providedActual.not)))⟩

theorem distant_identity_breach_iff
    (operator distant shown actualOther providedActual : FactStatus) :
    distantIdentityBreach.expected operator distant shown actualOther providedActual =
        .established ↔
      operator = .established ∧ distant = .established ∧
        (shown = .negated ∨ (actualOther = .established ∧ providedActual = .negated)) := by
  simp [distantIdentityBreach, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

theorem distant_identity_self_only (actualOther : FactStatus) :
    distantIdentityBreach.expected .established .established .established actualOther .negated =
        .negated ↔ actualOther = .negated := by
  cases actualOther <;> decide

/-- 租赁柜台、场地或集中式体验等方式标明真实名称和标记。输出为违反条件。 -/
@[legal_model] def rentalIdentityBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 13) "3"
        "经营者租赁他人柜台或者场地提供商品或者服务，或者通过宣讲、抽奖、集中式体验等方式提供商品或者服务的，应当以显著方式标明其真实名称和标记。"
     methods := [.literal]
     conclusion := "通过租赁柜台场地或宣讲抽奖集中式体验等方式经营而未显著标明真实名称标记，违反条件成立。"
     scopeNote := "只核经营者自身标识义务，不核出租者的场内管理义务。"
     externalFacts := ["经营者身份、属于租赁柜台场地或宣讲抽奖集中式体验等方式、已显著标明真实名称和标记。"] },
   fun operator covered shown => operator.and (covered.and shown.not)⟩

theorem rental_identity_breach_iff (operator covered shown : FactStatus) :
    rentalIdentityBreach.expected operator covered shown = .established ↔
      operator = .established ∧ covered = .established ∧ shown = .negated := by
  simp [rentalIdentityBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 柜台场地出租者的场内经营管理制度、核验更新公示和查询义务。 -/
@[legal_model] def lessorManagementBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 13) "3"
        "柜台、场地的出租者应当建立场内经营管理制度，核验、更新、公示经营者的相关信息，供消费者查询。"
     methods := [.literal]
     conclusion := "出租者未建立制度、未核验、未更新、未公示相关信息或未供查询，任一缺失即违反。"
     scopeNote := "五项管理义务分别核定；出租者与承租经营者身份可并存。"
     externalFacts := ["出租者身份、建立场内经营管理制度、核验信息、更新信息、公示信息、可供消费者查询。"] },
   fun lessor system verify update publicize queryable =>
     lessor.and ((FactStatus.all [system, verify, update, publicize, queryable]).not)⟩

theorem lessor_management_breach_iff
    (lessor system verify update publicize queryable : FactStatus) :
    lessorManagementBreach.expected lessor system verify update publicize queryable =
        .established ↔
      lessor = .established ∧
        (system = .negated ∨ verify = .negated ∨ update = .negated ∨
          publicize = .negated ∨ queryable = .negated) := by
  simp [lessorManagementBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, FactStatus.all]

-- Art 14
/-- 直播营销平台制度与争议解决机制；发生争议后应消费者要求提供必要信息。 -/
@[legal_model] def platformDisputeBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 14) "2"
        "直播营销平台经营者应当建立健全消费者权益保护制度，明确消费争议解决机制。发生消费争议的，直播营销平台经营者应当根据消费者的要求提供直播间运营者、直播营销人员相关信息以及相关经营活动记录等必要信息。"
     methods := [.literal]
     conclusion := "第一项核制度与争议机制缺失；第二项核发生争议后应要求未提供人员信息和经营活动记录。"
     scopeNote := "第一项不要求先发生争议；第二项以发生争议并提出要求为前提。"
     externalFacts := ["直播营销平台经营者身份、建立消费者权益保护制度、明确消费争议解决机制、发生消费争议、消费者提出要求、提供人员信息、提供经营活动记录。"] },
   fun platform system mechanism dispute requested providedInfo providedRecords =>
     (platform.and ((FactStatus.all [system, mechanism]).not),
      platform.and (dispute.and (requested.and ((providedInfo.and providedRecords).not))))⟩

theorem platform_system_breach_iff (platform system mechanism : FactStatus) :
    (platformDisputeBreach.expected platform system mechanism .negated .negated
      .established .established).1 = .established ↔
        platform = .established ∧ (system = .negated ∨ mechanism = .negated) := by
  simp [platformDisputeBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, FactStatus.all]

theorem platform_disclosure_breach_iff
    (platform dispute requested providedInfo providedRecords : FactStatus) :
    (platformDisputeBreach.expected platform .established .established dispute requested
      providedInfo providedRecords).2 = .established ↔
        platform = .established ∧ dispute = .established ∧ requested = .established ∧
        (providedInfo = .negated ∨ providedRecords = .negated) := by
  simp [platformDisputeBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff]

theorem platform_no_dispute_no_disclosure_duty (platform requested : FactStatus) :
    (platformDisputeBreach.expected platform .established .established .negated requested
      .negated .negated).2 = .negated := by
  cases platform <;> cases requested <;> decide

/-- 直播间运营者、直播营销人员发布内容构成商业广告时的广告义务。 -/
@[legal_model] def liveAdDutyBreach : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 14) "3"
        "直播间运营者、直播营销人员发布的直播内容构成商业广告的，应当依照《中华人民共和国广告法》的有关规定履行广告发布者、广告经营者或者广告代言人的义务。"
     methods := [.literal, .systematic]
     conclusion := "直播内容构成商业广告但未履行相应广告义务时，违反条件成立。"
     scopeNote := "仅核构成商业广告后的义务违反，广告义务的具体内容依广告法另查。"
     externalFacts := ["属于直播间运营者或直播营销人员、直播内容构成商业广告、已履行相应广告义务。"] },
   fun actor contentIsAd fulfilled => actor.and (contentIsAd.and fulfilled.not)⟩

theorem live_ad_duty_breach_iff (actor contentIsAd fulfilled : FactStatus) :
    liveAdDutyBreach.expected actor contentIsAd fulfilled = .established ↔
      actor = .established ∧ contentIsAd = .established ∧ fulfilled = .negated := by
  simp [liveAdDutyBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

-- Art 15
/-- 虚假或引人误解宣传下的功效虚构夸大并诱导老年人等购买。输出为违反条件。 -/
@[legal_model] def elderInducementBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 15) "1"
        "经营者不得通过虚假或者引人误解的宣传，虚构或者夸大商品或者服务的治疗、保健、养生等功效，诱导老年人等消费者购买明显不符合其实际需求的商品或者服务。"
     methods := [.literal]
     conclusion := "虚假或引人误解宣传、虚构夸大功效、诱导购买、明显不符合实际需求同时成立时，违反条件成立。"
     scopeNote := "保护对象不限于老年人，条文使用“老年人等消费者”；各要件分别核定。"
     externalFacts := ["经营者身份、进行虚假或引人误解宣传、虚构或夸大功效、诱导购买、商品或服务明显不符合消费者实际需求。"] },
   fun operator falseMisleading fabricatedExaggerated induced unsuitable =>
     operator.and (falseMisleading.and (fabricatedExaggerated.and (induced.and unsuitable)))⟩

theorem elder_inducement_iff
    (operator falseMisleading fabricatedExaggerated induced unsuitable : FactStatus) :
    elderInducementBreach.expected operator falseMisleading fabricatedExaggerated induced unsuitable =
        .established ↔
      operator = .established ∧ falseMisleading = .established ∧
      fabricatedExaggerated = .established ∧ induced = .established ∧ unsuitable = .established := by
  simp [elderInducementBreach, FactStatus.and_eq_established_iff]

theorem elder_inducement_unsuitable_required (induced : FactStatus) :
    elderInducementBreach.expected .established .established .established induced .negated = .negated ∧
    elderInducementBreach.expected .established .established .established .established .undetermined =
      .undetermined := by
  cases induced <;> decide

-- Art 16
/-- 网络游戏服务时段时长等规则合规，以及未成年人时间、权限、消费管理和用户核验。 -/
@[legal_model] def minorGameBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 16) "1"
        "经营者提供网络游戏服务的，应当符合国家关于网络游戏服务相关时段、时长、功能和内容等方面的规定和标准，针对未成年人设置相应的时间管理、权限管理、消费管理等功能，在注册、登录等环节严格进行用户核验，依法保护未成年人身心健康。"
     methods := [.literal]
     conclusion := "第一项核国家游戏服务规定标准；第二项核未成年人三项管理功能和注册登录核验，任一缺失即违反。"
     scopeNote := "只核本条规定，不判断具体年龄段分级、防沉迷技术标准或未成年人身份。"
     externalFacts := ["经营者提供网络游戏服务、符合国家规定和标准、设置时间管理功能、权限管理功能、消费管理功能、注册环节核验、登录环节核验。"] },
   fun provider game rules timeMgmt permissionMgmt consumptionMgmt regVerify loginVerify =>
     (provider.and (game.and rules.not),
      provider.and (game.and ((FactStatus.all [timeMgmt, permissionMgmt, consumptionMgmt,
        regVerify, loginVerify]).not)))⟩

theorem minor_game_rules_breach_iff (provider game rules : FactStatus) :
    (minorGameBreach.expected provider game rules .established .established .established
      .established .established).1 = .established ↔
        provider = .established ∧ game = .established ∧ rules = .negated := by
  simp [minorGameBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem minor_game_management_breach_iff
    (provider game timeMgmt permissionMgmt consumptionMgmt regVerify loginVerify : FactStatus) :
    (minorGameBreach.expected provider game .established timeMgmt permissionMgmt consumptionMgmt
      regVerify loginVerify).2 = .established ↔
        provider = .established ∧ game = .established ∧
          (timeMgmt = .negated ∨ permissionMgmt = .negated ∨ consumptionMgmt = .negated ∨
            regVerify = .negated ∨ loginVerify = .negated) := by
  simp [minorGameBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, FactStatus.all]

-- Art 17
/-- 利用格式条款不合理免责、加重责任或限制消费者权利。输出为违反条件。 -/
@[legal_model] def formatClauseBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 17) "1"
        "经营者使用格式条款的，应当遵守消费者权益保护法第二十六条的规定。经营者不得利用格式条款不合理地免除或者减轻其责任、加重消费者的责任或者限制消费者依法变更或者解除合同、选择诉讼或者仲裁解决消费争议、选择其他经营者的商品或者服务等权利。"
     methods := [.literal, .systematic]
     conclusion := "使用格式条款且不合理地免除减轻自身责任、加重消费者责任或限制三类权利之一，违反条件成立。"
     scopeNote := "“不合理地”作为共同限定事实；具体免除、减轻、加重或限制行为分别核定，不重复判断消保法第二十六条其他要件。"
     externalFacts := ["经营者身份、使用格式条款、条款不合理、免除或减轻经营者责任、加重消费者责任、限制变更解除合同、限制选择诉讼或仲裁、限制选择其他经营者。"] },
   fun operator uses unreason exempts aggravates restrictChange restrictForum restrictOther =>
     operator.and (uses.and (unreason.and (
       (exempts.or (aggravates.or (restrictChange.or (restrictForum.or restrictOther)))))))⟩

theorem format_clause_breach_iff
    (operator uses unreason exempts aggravates restrictChange restrictForum restrictOther : FactStatus) :
    formatClauseBreach.expected operator uses unreason exempts aggravates restrictChange
        restrictForum restrictOther = .established ↔
      operator = .established ∧ uses = .established ∧ unreason = .established ∧
        (exempts = .established ∨ aggravates = .established ∨
          restrictChange = .established ∨ restrictForum = .established ∨
          restrictOther = .established) := by
  simp [formatClauseBreach, FactStatus.and_eq_established_iff, or_eq_established_iff]

theorem format_clause_reasonable_excludes_breach
    (operator uses exempts : FactStatus) :
    formatClauseBreach.expected operator uses .negated exempts .established
      .established .established .established = .negated := by
  cases operator <;> cases uses <;> cases exempts <;> decide

-- Art 18
/-- 约定期限不得低于国家规定要求。未提供任一期限数值时保持未定。 -/
@[legal_model] def warrantyFloor : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 18) "1"
        "经营者与消费者约定承担退货、更换、修理等义务的有效期限不得低于国家有关规定的要求。"
     methods := [.literal]
     conclusion := "约定期限不低于国家规定下限时条件成立；缺少任一期限数值时不作结论。"
     scopeNote := "期限以已核定的自然日数表示；不同商品或服务类别的国家规定下限作为外部事实提供。"
     assumptions := ["比较单位为日，未核起算和日历换算时不得填入具体日数。"]
     externalFacts := ["约定的退换修有效期限日数、国家有关规定的最低期限日数。"] },
   fun agreed minimum =>
     match agreed, minimum with
     | some a, some m => .ofBool (decide (m ≤ a))
     | _, _ => .undetermined⟩

theorem warranty_floor_iff (a m : Nat) :
    warrantyFloor.expected (some a) (some m) = .established ↔ m ≤ a := by
  by_cases h : m ≤ a <;> simp [warrantyFloor, FactStatus.ofBool, h]

theorem warranty_floor_edges :
    warrantyFloor.expected (some 29) (some 30) = .negated ∧
    warrantyFloor.expected (some 30) (some 30) = .established ∧
    warrantyFloor.expected (some 31) (some 30) = .established := by
  decide

theorem warranty_floor_missing (a : Option Nat) :
    warrantyFloor.expected none a = .undetermined ∧
    warrantyFloor.expected a none = .undetermined := by
  cases a <;> simp [warrantyFloor]

/-- 有效期限起算：一般自交付或服务完结，需另行安装的从安装完成起算。 -/
@[legal_model] def warrantyStartWithin :
    LegalModel (FactStatus → Option Nat → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 18) "1"
        "有效期限自经营者向消费者交付商品或者提供服务完结之日起计算，需要经营者另行安装的商品，有效期限自商品安装完成之日起计算。"
     methods := [.literal]
     conclusion := "安装状态确定后按对应起算点计算已过日数；未超过约定期限则条件成立，缺少日数或安装状态未定时保持未定。"
     scopeNote := "只核起算点，不判断退货更换修理是否符合实体条件；已过日数须从相应法定起算点核定。"
     assumptions := ["已过日数以日计，含约定期限届满日；起算日或申请日缺失时不得填数。"]
     externalFacts := ["是否需要另行安装、约定有效期限日数、自交付或服务完结起已过日数、自安装完成起已过日数。"] },
   fun installed agreed fromDelivery fromInstall =>
     match installed with
     | .established =>
       match agreed, fromInstall with
       | some a, some d => .ofBool (decide (d ≤ a))
       | _, _ => .undetermined
     | .negated =>
       match agreed, fromDelivery with
       | some a, some d => .ofBool (decide (d ≤ a))
       | _, _ => .undetermined
     | .undetermined => .undetermined⟩

theorem warranty_install_start_iff (a d : Nat) :
    warrantyStartWithin.expected .established (some a) none (some d) = .established ↔ d ≤ a := by
  by_cases h : d ≤ a <;> simp [warrantyStartWithin, FactStatus.ofBool, h]

theorem warranty_delivery_start_iff (a d : Nat) :
    warrantyStartWithin.expected .negated (some a) (some d) none = .established ↔ d ≤ a := by
  by_cases h : d ≤ a <;> simp [warrantyStartWithin, FactStatus.ofBool, h]

theorem warranty_install_unknown_blocks (a d : Nat) :
    warrantyStartWithin.expected .undetermined (some a) (some d) (some d) = .undetermined := by
  rfl

theorem warranty_start_missing_days (installed : FactStatus) :
    warrantyStartWithin.expected installed (some 30) none none = .undetermined ∧
    warrantyStartWithin.expected installed none (some 1) (some 1) = .undetermined := by
  cases installed <;> decide

/-- 更换义务履行后，更换、修理等义务的有效期限自更换完成之日重新计算。 -/
@[legal_model] def warrantyReplacementWithin :
    LegalModel (FactStatus → Option Nat → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 18) "1"
        "经营者向消费者履行更换义务后，承担更换、修理等义务的有效期限自更换完成之日起重新计算。"
     methods := [.literal]
     conclusion := "已更换的按更换完成日起算日数，未更换的按原交付起算日数；超过约定期限则不成立。"
     scopeNote := "只核更换后的期限重新计算，不核修理时间扣除与期限下限。"
     assumptions := ["已过日数以日计，含约定期限届满日。"]
     externalFacts := ["是否已履行更换、约定有效期限日数、自更换完成起已过日数、自原交付起已过日数。"] },
   fun replaced agreed fromReplacement fromDelivery =>
     match replaced with
     | .established =>
       match agreed, fromReplacement with
       | some a, some d => .ofBool (decide (d ≤ a))
       | _, _ => .undetermined
     | .negated =>
       match agreed, fromDelivery with
       | some a, some d => .ofBool (decide (d ≤ a))
       | _, _ => .undetermined
     | .undetermined => .undetermined⟩

theorem warranty_replacement_restarts (a d : Nat) :
    warrantyReplacementWithin.expected .established (some a) (some d) none = .established ↔
      d ≤ a := by
  by_cases h : d ≤ a <;> simp [warrantyReplacementWithin, FactStatus.ofBool, h]

theorem warranty_no_replacement_uses_delivery (a d : Nat) :
    warrantyReplacementWithin.expected .negated (some a) none (some d) = .established ↔
      d ≤ a := by
  by_cases h : d ≤ a <;> simp [warrantyReplacementWithin, FactStatus.ofBool, h]

theorem warranty_replacement_unknown_blocks (a d : Nat) :
    warrantyReplacementWithin.expected .undetermined (some a) (some 1) (some d) = .undetermined := by
  rfl

/-- 修理时间不计入有效期限。时钟日数减去修理日数后比较约定期限。 -/
@[legal_model] def warrantyRepairExcludedWithin :
    LegalModel (Option Nat → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 18) "1"
        "经营者修理的时间不计入上述有效期限。"
     methods := [.literal]
     conclusion := "已核时钟经过日数与修理日数时，扣除修理日数后的净日数不超过约定期限则成立。"
     scopeNote := "修理日数大于已过时钟日数属于矛盾输入，保持未定；不核其他期限中止情形。"
     assumptions := ["时钟经过日数与修理日数均以日计；净日数包含届满日。"]
     externalFacts := ["约定有效期限日数、自起算点经过日数、期间内修理日数。"] },
   fun agreed clock repair =>
     match agreed, clock, repair with
     | some a, some c, some r =>
       if r ≤ c then .ofBool (decide (c - r ≤ a)) else .undetermined
     | _, _, _ => .undetermined⟩

theorem warranty_repair_exclusion_iff (a c r : Nat) (h : r ≤ c) :
    warrantyRepairExcludedWithin.expected (some a) (some c) (some r) = .established ↔
      c - r ≤ a := by
  simp only [warrantyRepairExcludedWithin, h, ite_true, FactStatus.ofBool]
  by_cases hle : c - r ≤ a
  · simp [hle]
  · simp [hle]

theorem warranty_repair_exclusion_edges :
    warrantyRepairExcludedWithin.expected (some 60) (some 65) (some 4) = .negated ∧
    warrantyRepairExcludedWithin.expected (some 60) (some 65) (some 5) = .established ∧
    warrantyRepairExcludedWithin.expected (some 60) (some 65) (some 6) = .established := by
  decide

theorem warranty_repair_inconsistent (a c r : Nat) (h : c < r) :
    warrantyRepairExcludedWithin.expected (some a) (some c) (some r) = .undetermined ∧
    warrantyRepairExcludedWithin.expected (some a) none (some r) = .undetermined := by
  simp [warrantyRepairExcludedWithin, show ¬ r ≤ c by omega]

/-- 退货退款价格：以购货凭证价格为准，经营者证明实际支付价不同时按实际支付价。 -/
@[legal_model] def refundPrice :
    LegalModel (FactStatus → Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 18) "2"
        "经营者依照国家有关规定或者与消费者约定履行退货义务的，应当按照发票等购货凭证或者服务单据上显示的价格一次性退清相关款项。经营者能够证明消费者实际支付的价格与发票等购货凭证或者服务单据上显示的价格不一致的，按照消费者实际支付的价格退清相关款项。"
     methods := [.literal]
     conclusion := "证明实际支付价与凭证价不一致时退实际支付价，否则退凭证显示价格；价格缺失或证明状态未定时无结论。"
     scopeNote := "金额以分为单位；仅核退款价格选取，不核是否满足退货条件及一次退清期限。"
     externalFacts := ["经营者是否证明实际支付价与凭证价不一致、凭证显示价格（分）、实际支付价格（分）。"] },
   fun proven invoice actual =>
     match invoice, actual with
     | none, _ => none
     | _, none => none
     | some inv, some act =>
       if proven = .established then
         if act ≠ inv then some act else some inv
       else if proven = .negated then some inv
       else if act = inv then some inv else none⟩

theorem refund_price_proved_different (inv act : Nat) (h : act ≠ inv) :
    refundPrice.expected .established (some inv) (some act) = some act := by
  simp [refundPrice, h]

theorem refund_price_proved_equal (inv : Nat) :
    refundPrice.expected .established (some inv) (some inv) = some inv := by
  simp [refundPrice]

theorem refund_price_default_invoice (inv act : Nat) :
    refundPrice.expected .negated (some inv) (some act) = some inv := by
  simp [refundPrice]

theorem refund_price_unknown_different (inv act : Nat) (h : act ≠ inv) :
    refundPrice.expected .undetermined (some inv) (some act) = none := by
  simp [refundPrice, h]

theorem refund_price_equal_known (inv : Nat) :
    refundPrice.expected .undetermined (some inv) (some inv) = some inv := by
  simp [refundPrice]

theorem refund_price_missing :
    refundPrice.expected .established none (some 100) = none ∧
    refundPrice.expected .established (some 100) none = none := by
  constructor <;> rfl

-- Art 19
/-- 不得擅自扩大不适用无理由退货的商品范围。输出为违反条件。 -/
@[legal_model] def returnScopeBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 19) "1"
        "经营者通过网络、电视、电话、邮购等方式销售商品的，应当遵守消费者权益保护法第二十五条规定，不得擅自扩大不适用无理由退货的商品范围。"
     methods := [.literal, .systematic]
     conclusion := "远程销售中，商品不属于法定例外却由经营者排除无理由退货时，违反条件成立。"
     scopeNote := "法定例外范围依消费者权益保护法第二十五条另核；本项只判断是否越界排除。"
     externalFacts := ["经营者身份、远程销售商品、商品属于法定不适用例外、经营者将商品排除在无理由退货之外。"] },
   fun operator remote statutoryException excludedByOperator =>
     operator.and (remote.and (statutoryException.not.and excludedByOperator))⟩

theorem return_scope_breach_iff
    (operator remote statutoryException excludedByOperator : FactStatus) :
    returnScopeBreach.expected operator remote statutoryException excludedByOperator =
        .established ↔
      operator = .established ∧ remote = .established ∧
      statutoryException = .negated ∧ excludedByOperator = .established := by
  simp [returnScopeBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem return_scope_exception_unknown :
    returnScopeBreach.expected .established .established .undetermined .established = .undetermined ∧
    returnScopeBreach.expected .established .established .established .established = .negated := by
  decide

/-- 第一项核显著标注，第二项核默认勾选，第三项核拒绝无理由退货是否欠缺确认。 -/
@[legal_model] def returnMarkingBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 19) "2"
        "经营者应当以显著方式对不适用无理由退货的商品进行标注，提示消费者在购买时进行确认，不得将不适用无理由退货作为消费者默认同意的选项。未经消费者确认，经营者不得拒绝无理由退货。"
     methods := [.literal]
     conclusion := "第一项为未显著标注；第二项为设为默认同意；第三项为未经确认即拒绝无理由退货。"
     scopeNote := "三项独立判断；拒绝退货在商品属于例外且已确认时不落入第三项，其他违法拒绝另查。"
     externalFacts := ["经营者身份、远程销售、商品属不适用例外、显著标注、购买时经消费者确认、设为默认同意选项、拒绝无理由退货。"] },
   fun operator remote excluded marked confirmed defaultOption refused =>
     (operator.and (remote.and (excluded.and marked.not)),
      operator.and (remote.and (excluded.and defaultOption)),
      operator.and (remote.and (refused.and ((excluded.and confirmed).not))))⟩

theorem return_marking_breach_iff (operator remote excluded marked : FactStatus) :
    (returnMarkingBreach.expected operator remote excluded marked .established .negated
      .negated).1 = .established ↔
        operator = .established ∧ remote = .established ∧ excluded = .established ∧
        marked = .negated := by
  simp [returnMarkingBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem return_default_option_breach_iff (operator remote excluded defaultOption : FactStatus) :
    (returnMarkingBreach.expected operator remote excluded .established .established
      defaultOption .negated).2.1 = .established ↔
        operator = .established ∧ remote = .established ∧ excluded = .established ∧
        defaultOption = .established := by
  simp [returnMarkingBreach, FactStatus.and_eq_established_iff]

theorem return_refusal_breach_iff (operator remote excluded confirmed refused : FactStatus) :
    (returnMarkingBreach.expected operator remote excluded .established confirmed .negated
      refused).2.2 = .established ↔
        operator = .established ∧ remote = .established ∧ refused = .established ∧
        (excluded = .negated ∨ confirmed = .negated) := by
  simp [returnMarkingBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff]

theorem confirmed_exception_lawful_refusal (operator : FactStatus) :
    (returnMarkingBreach.expected operator .established .established .established .established
      .negated .established).2.2 = .negated := by
  cases operator <;> decide

/-- 基于查验或合理调试且不影响原有品质、功能和外观的退货。输出为拒绝退货的违反条件。 -/
@[legal_model] def openedGoodsReturnBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 19) "3"
        "消费者退货的商品应当完好。消费者基于查验需要打开商品包装，或者为确认商品的品质和功能进行合理调试而不影响商品原有品质、功能和外观的，经营者应当予以退货。"
     methods := [.literal]
     conclusion := "远程销售中商品完好，因查验开包装或合理调试且不影响原有品质功能外观，经营者仍拒绝退货时违反条件成立。"
     scopeNote := "只核查验开包装或合理调试后的退货义务；商品不完好或已影响原有状态时本句不直接适用。"
     externalFacts := ["经营者身份、远程销售、消费者已退货、商品完好、基于查验打开包装或为确认品质功能合理调试、未影响原有品质功能和外观、经营者拒绝退货。"] },
   fun operator remote returned intact openedOrTested affectsOriginal refused =>
     operator.and (remote.and (returned.and (intact.and (
       openedOrTested.and (affectsOriginal.not.and refused)))))⟩

theorem opened_goods_return_breach_iff
    (operator remote returned intact openedOrTested affectsOriginal refused : FactStatus) :
    openedGoodsReturnBreach.expected operator remote returned intact openedOrTested
        affectsOriginal refused = .established ↔
      operator = .established ∧ remote = .established ∧ returned = .established ∧
      intact = .established ∧ openedOrTested = .established ∧ affectsOriginal = .negated ∧
      refused = .established := by
  simp [openedGoodsReturnBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem opened_goods_affect_excludes_sentence :
    openedGoodsReturnBreach.expected .established .established .established .established
      .established .established .established = .negated ∧
    openedGoodsReturnBreach.expected .established .established .established .established
      .established .undetermined .established = .undetermined := by
  decide

-- Art 20
/-- 押金收取前约定退还方式、程序和时限，且不得设置不合理条件。 -/
@[legal_model] def depositAgreementBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 20) "1"
        "经营者提供商品或者服务时收取押金的，应当事先与消费者约定退还押金的方式、程序和时限，不得对退还押金设置不合理条件。"
     methods := [.literal]
     conclusion := "收取押金但未事先约定期限、方式、程序中任一项，或者设置不合理条件时，违反条件成立。"
     scopeNote := "只核押金退还约定与条件合理性，不核是否符合实体退还条件。"
     externalFacts := ["经营者身份、收取押金、事先约定退还方式、约定退还程序、约定退还时限、设置不合理条件。"] },
   fun operator charges agreedMethod agreedProcedure agreedDeadline unreasonableCondition =>
     operator.and (charges.and ((FactStatus.all [agreedMethod, agreedProcedure, agreedDeadline,
       unreasonableCondition.not]).not))⟩

theorem deposit_agreement_breach_iff
    (operator charges agreedMethod agreedProcedure agreedDeadline unreasonableCondition : FactStatus) :
    depositAgreementBreach.expected operator charges agreedMethod agreedProcedure agreedDeadline
        unreasonableCondition = .established ↔
      operator = .established ∧ charges = .established ∧
        (agreedMethod = .negated ∨ agreedProcedure = .negated ∨ agreedDeadline = .negated ∨
          unreasonableCondition = .established) := by
  simp [depositAgreementBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, not_eq_negated_iff, FactStatus.all]

/-- 符合条件且消费者要求退还押金时的及时退还义务。输出为违反条件。 -/
@[legal_model] def depositRefundBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 20) "2"
        "消费者要求退还押金，符合押金退还条件的，经营者应当及时退还。"
     methods := [.literal]
     conclusion := "消费者提出退还要求且符合条件，经营者未及时退还时，违反条件成立。"
     scopeNote := "“及时”作为外部事实核定；是否符合退还条件另依约定和事实判断。"
     externalFacts := ["经营者身份、收取押金、消费者要求退还、符合押金退还条件、及时退还。"] },
   fun operator charged requested conditionsMet timelyRefunded =>
     operator.and (charged.and (requested.and (conditionsMet.and timelyRefunded.not)))⟩

theorem deposit_refund_breach_iff
    (operator charged requested conditionsMet timelyRefunded : FactStatus) :
    depositRefundBreach.expected operator charged requested conditionsMet timelyRefunded =
        .established ↔
      operator = .established ∧ charged = .established ∧ requested = .established ∧
      conditionsMet = .established ∧ timelyRefunded = .negated := by
  simp [depositRefundBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem deposit_conditions_unknown_blocks :
    depositRefundBreach.expected .established .established .established .undetermined .negated =
        .undetermined ∧
    depositRefundBreach.expected .established .established .established .negated .negated =
        .negated := by
  decide

-- Art 21
/-- 停业或迁址前30日公告及有效联系方式。日数缺失或不足30日均作区分。 -/
@[legal_model] def closureNoticeBreach :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 21) "1"
        "经营者决定停业或者迁移服务场所的，应当提前30日在其经营场所、网站、网店首页等的醒目位置公告经营者的有效联系方式等信息。"
     methods := [.literal]
     conclusion := "决定停业或迁址，但提前公告不足30日、未在醒目位置公告或未公告有效联系方式等信息时，违反条件成立。"
     scopeNote := "只核30日提前量和醒目位置公告义务；“30日”按日数直接比较，不折算自然月。"
     assumptions := ["提前日数从已核定公告日与停业迁址日的间隔取得；日期或间隔未定时不填数。"]
     externalFacts := ["经营者身份、决定停业或迁移服务场所、提前公告日数、在经营场所或网站网店首页等醒目位置公告、公告有效联系方式等信息。"] },
   fun operator decides daysBefore prominent contact =>
     let daysOk : FactStatus := match daysBefore with
       | none => .undetermined
       | some d => .ofBool (decide (30 ≤ d))
     operator.and (decides.and ((FactStatus.all [daysOk, prominent, contact]).not))⟩

theorem closure_notice_iff (operator decides : FactStatus) (d : Nat)
    (prominent contact : FactStatus) :
    closureNoticeBreach.expected operator decides (some d) prominent contact = .established ↔
      operator = .established ∧ decides = .established ∧
        (d < 30 ∨ prominent = .negated ∨ contact = .negated) := by
  by_cases h : 30 ≤ d
  · have hlt : ¬ d < 30 := by omega
    simp [closureNoticeBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
      and_eq_negated_iff, FactStatus.ofBool, h, hlt, FactStatus.all]
  · have hlt : d < 30 := by omega
    simp [closureNoticeBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
      and_eq_negated_iff, FactStatus.ofBool, h, hlt, FactStatus.all]

theorem closure_notice_edges :
    closureNoticeBreach.expected .established .established (some 29) .established .established =
        .established ∧
    closureNoticeBreach.expected .established .established (some 30) .established .established =
        .negated ∧
    closureNoticeBreach.expected .established .established (some 31) .established .established =
        .negated := by
  decide

theorem closure_notice_missing_days :
    closureNoticeBreach.expected .established .established none .established .established =
        .undetermined ∧
    closureNoticeBreach.expected .established .established none .negated .established =
        .established := by
  decide

-- Art 22
/-- 预付款书面合同及四项约定内容。输出为违反条件。 -/
@[legal_model] def prepaymentContractBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 22) "1"
        "经营者以收取预付款方式提供商品或者服务的，应当与消费者订立书面合同，约定商品或者服务的具体内容、价款或者费用、预付款退还方式、违约责任等事项。"
     methods := [.literal]
     conclusion := "收取预付款但未订书面合同，或未约定具体内容、价款费用、预付款退还方式、违约责任任一项时，违反条件成立。"
     scopeNote := "“等事项”以四项明列内容为最低核对项，其他根据需要另核。"
     externalFacts := ["经营者身份、收取预付款、订立书面合同、约定商品服务具体内容、约定价款或费用、约定预付款退还方式、约定违约责任。"] },
   fun operator collects written content price refundMethod breachLiability =>
     operator.and (collects.and ((FactStatus.all [written, content, price, refundMethod,
       breachLiability]).not))⟩

theorem prepayment_contract_breach_iff
    (operator collects written content price refundMethod breachLiability : FactStatus) :
    prepaymentContractBreach.expected operator collects written content price refundMethod
        breachLiability = .established ↔
      operator = .established ∧ collects = .established ∧
        (written = .negated ∨ content = .negated ∨ price = .negated ∨
          refundMethod = .negated ∨ breachLiability = .negated) := by
  simp [prepaymentContractBreach, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, FactStatus.all]

/-- 收取预付款后按约定提供、不得降低质量、不得任意加价。输出为违反条件。 -/
@[legal_model] def prepaymentPerformanceBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 22) "2"
        "经营者收取预付款后，应当按照与消费者的约定提供商品或者服务，不得降低商品或者服务质量，不得任意加价。经营者未按照约定提供商品或者服务的，应当按照消费者的要求履行约定或者退还预付款。"
     methods := [.literal]
     conclusion := "收取预付款后未按约定提供、降低质量或任意加价，任一成立即违反。"
     scopeNote := "本项只核提供义务与质量和价格禁止；未按约定提供后的履行或退款选择另见下一模型。"
     externalFacts := ["经营者身份、已收取预付款、按约定提供商品或服务、降低质量、任意加价。"] },
   fun operator collected provided qualityReduced arbitraryIncrease =>
     operator.and (collected.and (provided.not.or (qualityReduced.or arbitraryIncrease)))⟩

theorem prepayment_performance_breach_iff
    (operator collected provided qualityReduced arbitraryIncrease : FactStatus) :
    prepaymentPerformanceBreach.expected operator collected provided qualityReduced
        arbitraryIncrease = .established ↔
      operator = .established ∧ collected = .established ∧
        (provided = .negated ∨ qualityReduced = .established ∨
          arbitraryIncrease = .established) := by
  simp [prepaymentPerformanceBreach, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

/-- 未按约定提供时的消费者选择权：要求履行或要求退还预付款。输出为违反条件。 -/
@[legal_model] def prepaymentRemedyBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 22) "2"
        "经营者未按照约定提供商品或者服务的，应当按照消费者的要求履行约定或者退还预付款。"
     methods := [.literal]
     conclusion := "收取预付款且未按约定提供，消费者要求履行而未履行，或要求退款而未退款时，违反条件成立。"
     scopeNote := "消费者选择履行或退款，二者不要求同时主张；未提出对应要求时本项不直接成立。"
     externalFacts := ["经营者身份、已收取预付款、消费者要求履行约定、消费者要求退还预付款、已履行、已退款。"] },
   fun operator collected demandedPerformance demandedRefund performed refunded =>
     operator.and (collected.and ((demandedPerformance.and performed.not).or (
       demandedRefund.and refunded.not)))⟩

theorem prepayment_remedy_breach_iff
    (operator collected demandedPerformance demandedRefund performed refunded : FactStatus) :
    prepaymentRemedyBreach.expected operator collected demandedPerformance demandedRefund
        performed refunded = .established ↔
      operator = .established ∧ collected = .established ∧
        ((demandedPerformance = .established ∧ performed = .negated) ∨
          (demandedRefund = .established ∧ refunded = .negated)) := by
  simp [prepaymentRemedyBreach, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

theorem prepayment_only_remedy_missing :
    prepaymentRemedyBreach.expected .established .established .negated .negated .negated
      .negated = .negated ∧
    prepaymentRemedyBreach.expected .established .established .undetermined .negated .negated
      .negated = .undetermined := by
  decide

/-- 出现重大经营风险时停止收取预付款。输出为违反条件。 -/
@[legal_model] def stopCollectionBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 22) "3"
        "经营者出现重大经营风险，有可能影响经营者按照合同约定或者交易习惯正常提供商品或者服务的，应当停止收取预付款。"
     methods := [.literal]
     conclusion := "出现重大经营风险且可能影响正常提供，仍继续收取预付款时，违反条件成立。"
     scopeNote := "重大经营风险和可能影响正常提供分别作为外部事实核定。"
     externalFacts := ["经营者身份、出现重大经营风险、可能影响按合同或交易习惯正常提供、继续收取预付款。"] },
   fun operator majorRisk mayAffect continued =>
     operator.and (majorRisk.and (mayAffect.and continued))⟩

theorem stop_collection_breach_iff
    (operator majorRisk mayAffect continued : FactStatus) :
    stopCollectionBreach.expected operator majorRisk mayAffect continued = .established ↔
      operator = .established ∧ majorRisk = .established ∧ mayAffect = .established ∧
      continued = .established := by
  simp [stopCollectionBreach, FactStatus.and_eq_established_iff]

/-- 停业或迁址时提前告知消费者并履行第21条公告义务。输出为违反条件。 -/
@[legal_model] def prepayClosureNoticeBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 22) "3"
        "经营者决定停业或者迁移服务场所的，应当提前告知消费者，并履行本条例第二十一条规定的义务。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 21) "1"
        "经营者决定停业或者迁移服务场所的，应当提前30日在其经营场所、网站、网店首页等的醒目位置公告经营者的有效联系方式等信息。",
       .relatedProvision, "第二十一条的30日公告和有效联系方式等义务并入本项核对。"⟩]
     conclusion := "决定停业或迁址，未提前告知消费者或未履行第21条义务时，违反条件成立。"
     scopeNote := "第21条义务是否履行作为外部事实传入；不重复评价第21条内部各项。"
     externalFacts := ["经营者身份、决定停业或迁移服务场所、提前告知消费者、已履行第21条公告义务。"] },
   fun operator decides notified article21Done =>
     operator.and (decides.and ((notified.and article21Done).not))⟩

theorem prepay_closure_notice_breach_iff
    (operator decides notified article21Done : FactStatus) :
    prepayClosureNoticeBreach.expected operator decides notified article21Done = .established ↔
      operator = .established ∧ decides = .established ∧
        (notified = .negated ∨ article21Done = .negated) := by
  simp [prepayClosureNoticeBreach, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, not_eq_established_iff]

/-- 未消费预付款余额的退款及缺口（分）。第一项为违反条件，第二项为计算缺口。 -/
@[legal_model] def unusedBalanceRefund :
    LegalModel (FactStatus → FactStatus → Option Nat → Option Nat → FactStatus × Option Nat) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 22) "3"
        "消费者依照国家有关规定或者合同约定，有权要求经营者继续履行提供商品或者服务的义务，或者要求退还未消费的预付款余额。"
     methods := [.literal, .systematic]
     conclusion := "有权要求退款且已要求，但未消费余额尚有未退缺口时，第一项违反条件成立；第二项给出未退余额缺口（分）。"
     scopeNote := "余额和已退款额以分为单位；未消费余额为零时视为无缺口；金额未定时保持未定。"
     externalFacts := ["依国家规定或合同约定有权要求退款、消费者要求退还余额、未消费预付款余额（分）、经营者已退还金额（分）。"] },
   fun entitled requested unused refunded =>
     match unused with
     | none => (.undetermined, none)
     | some u =>
       if u = 0 then (.negated, some 0)
       else
         match refunded with
         | none => (.undetermined, none)
         | some r =>
           let gap := if r < u then u - r else 0
           (entitled.and (requested.and (.ofBool (decide (0 < gap)))), some gap)⟩

theorem unused_refund_gap_iff (entitled requested : FactStatus) (u r : Nat) (h : r < u) :
    (unusedBalanceRefund.expected entitled requested (some u) (some r)).1 = .established ↔
      entitled = .established ∧ requested = .established := by
  have hu : u ≠ 0 := by omega
  have hgap : 0 < u - r := by omega
  simp [unusedBalanceRefund, hu, h, FactStatus.and_eq_established_iff, FactStatus.ofBool, hgap]

theorem unused_refund_gap_amount (entitled requested : FactStatus) (u r : Nat) :
    (unusedBalanceRefund.expected entitled requested (some u) (some r)).2 =
      some (if r < u then u - r else 0) := by
  by_cases hu : u = 0
  · subst hu
    have hnot : ¬ r < 0 := by omega
    simp [unusedBalanceRefund, hnot]
  · simp [unusedBalanceRefund, hu]

theorem unused_refund_edges :
    (unusedBalanceRefund.expected .established .established (some 100) (some 99)).1 = .established ∧
    (unusedBalanceRefund.expected .established .established (some 100) (some 99)).2 = some 1 ∧
    (unusedBalanceRefund.expected .established .established (some 100) (some 100)).1 = .negated ∧
    (unusedBalanceRefund.expected .established .established (some 100) (some 101)).2 = some 0 ∧
    (unusedBalanceRefund.expected .established .established (some 0) none).1 = .negated := by
  decide

theorem unused_refund_missing (entitled requested : FactStatus) :
    (unusedBalanceRefund.expected entitled requested none (some 1)) = (.undetermined, none) ∧
    (unusedBalanceRefund.expected entitled requested (some 10) none) = (.undetermined, none) := by
  cases entitled <;> cases requested <;> decide

-- Art 24
/-- 未经同意发送商业性信息或拨打商业性电话。输出为违反条件。 -/
@[legal_model] def commercialContactBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 24) "1"
        "未经消费者同意，经营者不得向消费者发送商业性信息或者拨打商业性电话。"
     methods := [.literal]
     conclusion := "属于商业性信息或商业性电话、已发送或拨打且未经消费者同意时，违反条件成立。"
     scopeNote := "只核商业性信息和商业性电话；非商业性告知或服务通知另查。"
     externalFacts := ["经营者身份、属于商业性信息或商业性电话、已发送或拨打、消费者同意。"] },
   fun operator commercial contacted consent =>
     operator.and (commercial.and (contacted.and consent.not))⟩

theorem commercial_contact_breach_iff
    (operator commercial contacted consent : FactStatus) :
    commercialContactBreach.expected operator commercial contacted consent = .established ↔
      operator = .established ∧ commercial = .established ∧ contacted = .established ∧
      consent = .negated := by
  simp [commercialContactBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 已同意接收时提供明确便捷取消方式，消费者取消后立即停止。输出为违反条件。 -/
@[legal_model] def cancellationBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 24) "1"
        "消费者同意接收商业性信息或者商业性电话的，经营者应当提供明确、便捷的取消方式。消费者选择取消的，经营者应当立即停止发送商业性信息或者拨打商业性电话。"
     methods := [.literal]
     conclusion := "经同意接收但未提供明确便捷取消方式，或消费者取消后仍继续发送拨打时，违反条件成立。"
     scopeNote := "未取得同意发送拨打的情形由前段模型单独判断；本项核同意后的退出机制。"
     externalFacts := ["经营者身份、属于商业性信息或商业性电话、已发送或拨打、消费者同意接收、提供明确便捷取消方式、消费者选择取消、取消后继续发送或拨打。"] },
   fun operator commercial contacted consent providedCancel cancelled continued =>
     operator.and (commercial.and (contacted.and (consent.and (
       providedCancel.not.or (cancelled.and continued)))))⟩

theorem cancellation_breach_iff
    (operator commercial contacted consent providedCancel cancelled continued : FactStatus) :
    cancellationBreach.expected operator commercial contacted consent providedCancel cancelled
        continued = .established ↔
      operator = .established ∧ commercial = .established ∧ contacted = .established ∧
      consent = .established ∧
        (providedCancel = .negated ∨ (cancelled = .established ∧ continued = .established)) := by
  simp [cancellationBreach, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

theorem cancellation_method_required_even_without_request :
    cancellationBreach.expected .established .established .established .established .negated
      .negated .negated = .established ∧
    cancellationBreach.expected .established .established .established .established
      .established .established .established = .established := by
  decide

-- 回归检查条款定位与引用顺序。
example :
    let location := fun s : CnLaw.LawSource.SourceText =>
      (s.provision.article, s.provision.paragraph)
    [freeSafetyBreach.reading.source, freeDefectNoticeBreach.reading.source,
     defectMeasures.reading.source, recallDuties.reading.source, recallAssistBreach.reading.source,
     advertisingBreach.reading.source, differentialPricingBreach.reading.source,
     priceLabelBreach.reading.source, autoRenewalBreach.reading.source,
     choiceViolation.reading.source, promiseBreach.reading.source,
     premisesIdentityBreach.reading.source, distantIdentityBreach.reading.source,
     rentalIdentityBreach.reading.source, lessorManagementBreach.reading.source,
     platformDisputeBreach.reading.source, liveAdDutyBreach.reading.source,
     elderInducementBreach.reading.source, minorGameBreach.reading.source,
     formatClauseBreach.reading.source, warrantyFloor.reading.source,
     warrantyStartWithin.reading.source, warrantyReplacementWithin.reading.source,
     warrantyRepairExcludedWithin.reading.source, refundPrice.reading.source,
     returnScopeBreach.reading.source, returnMarkingBreach.reading.source,
     openedGoodsReturnBreach.reading.source, depositAgreementBreach.reading.source,
     depositRefundBreach.reading.source, closureNoticeBreach.reading.source,
     prepaymentContractBreach.reading.source, prepaymentPerformanceBreach.reading.source,
     prepaymentRemedyBreach.reading.source, stopCollectionBreach.reading.source,
     prepayClosureNoticeBreach.reading.source, unusedBalanceRefund.reading.source,
     commercialContactBreach.reading.source, cancellationBreach.reading.source].map location =
    [(7,"2"), (7,"2"), (8,"2"), (8,"2"), (8,"2"), (9,"1"), (9,"2"), (10,"1"), (10,"2"),
     (11,"1"), (12,"1"), (13,"1"), (13,"2"), (13,"3"), (13,"3"), (14,"2"), (14,"3"),
     (15,"1"), (16,"1"), (17,"1"), (18,"1"), (18,"1"), (18,"1"), (18,"1"), (18,"2"),
     (19,"1"), (19,"2"), (19,"3"), (20,"1"), (20,"2"), (21,"1"), (22,"1"), (22,"2"),
     (22,"2"), (22,"3"), (22,"3"), (22,"3"), (24,"1"), (24,"1")] := by rfl

end CnLaw.Semantics.CivilCommercial.ConsumerProtection.ImplementationObligations

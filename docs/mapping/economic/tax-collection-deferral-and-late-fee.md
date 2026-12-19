## 税收征收管理延期申报与预缴、延期缴纳、滞纳金与擅自减免决定无效

《中华人民共和国税收征收管理法》 · cn_05_012 · 2015-04-24 修正施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.TaxCollection.DeferralAndLateFee` · 命名空间 `CnLaw.Semantics.Economic.TaxCollection.DeferralAndLateFee`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 27.1 | 纳税人或者扣缴义务人身份、不能按期办理纳税申报或者报送代扣代缴、代收代缴税款报告表、经税务机关核准三要件同时成立时可以延期申报；任一要件被否定即不依本款延期申报；要件未定且可能影响结果时保留未定，要件被否定时即使其余未定也否定。 | `deferredFilingEligibility_established_iff`, `deferredFilingEligibility_negated_iff`, `deferredFilingEligibility_undetermined_cases` |
| 27.2 | 经核准延期办理申报、报送事项的，应当在纳税期内按照上期实际缴纳的税额或者税务机关核定的税额预缴税款。核准成立时按被选定的依据给出预缴金额，只校验被选定金额非负，未被选定的另一金额取值（含负数）不影响结果；核准被否定或未定时不产生金额，不编码为零；被选定金额为负属非法输入，不产生结果；结果金额恒非负且等于两依据之一。 | `deferredFilingPrepayment_prior_paid`, `deferredFilingPrepayment_assessed`, `deferredFilingPrepayment_unchosen_irrelevant`, `deferredFilingPrepayment_not_approved_none`, `deferredFilingPrepayment_negative_chosen_none`, `deferredFilingPrepayment_result_nonneg` |
| 31.2 | 纳税人因有特殊困难、不能按期缴纳税款、经省、自治区、直辖市国家税务局、地方税务局批准四要件同时成立，且延期月数大于零、不超过三个月时给出该月数；恰为三个月在上限之内，三个半月超过上限不产生结果，两个半月在上限之内，月数为零或为负不产生结果；任一要件被否定或未定时不产生结果。扣缴义务人不在本款主体范围内。 | `deferredPaymentMonths_some_iff`, `deferredPaymentMonths_result_bounds`, `deferredPaymentMonths_boundary`, `deferredPaymentMonths_unmet_none` |
| 32 | 纳税人未按照规定期限缴纳税款与扣缴义务人未按照规定期限解缴税款是并列触发情形，各有独立输入，任一成立时滞纳金为滞纳税款乘以滞纳天数再乘以万分之五，另一情形未定或被否定不影响结果；两种情形均未成立（均被否定或未定）时不产生金额，不编码为零；滞纳税款为负属非法输入，不产生结果；结果恒非负；滞纳金随滞纳天数单调不减。边界值：滞纳税款20000元滞纳1日为10元、2日为20元，滞纳0日或滞纳税款为零时为零。 | `lateFee_formula`, `lateFee_either_trigger_alone`, `lateFee_no_trigger_none`, `lateFee_negative_amount_none`, `lateFee_result_nonneg`, `lateFee_monotone_days`, `lateFee_boundary_values` |
| 33.2 | 作出减税、免税决定的主体属于地方各级人民政府、各级人民政府主管部门、单位和个人范围，且该决定为违反法律、行政法规规定擅自作出的减税、免税决定时，该决定依本款无效；任一要件被否定只表示不依本款无效，不判断该决定是否因其他规定无效或有效；一要件成立、另一未定时保留未定。 | `unauthorizedReliefDecisionVoid_established_iff`, `unauthorizedReliefDecisionVoid_negated_iff`, `unauthorizedReliefDecisionVoid_undetermined_cases` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S012），全法共94条。既有登记第35、38、39、40、51、52、88条不重证，在审专题涉及的核定、保全、强制执行、检查与罚则条款不在本专题内。资格类判断一律三态（强克莱尼语义），未定只在可能影响结果时传播；金额与延期月数用有理数表示。待法学复核：第27条第2款上期实际缴纳税额与税务机关核定税额二者以何者为预缴依据的选择标准及延期内结算金额；第31条第2款三个月的起算日与到期日历法计算、延期期间滞纳金是否加收；第32条滞纳天数起止日的历法认定。

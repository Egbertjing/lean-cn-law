import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第1、2、3、5、6、7、8、9条 · 立法目的、适用定义与总则职责

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰；开放
PR与Issue中无乡村振兴促进法专题。本专题接续其未
覆盖的第1、2、3、5、6、7、8、9条。第4条引文止于
冒号、五项原则镜像未逐句收录，不在本专题范围内，
不编造各项原文。第74条施行条款按仓库统一效力
事件机制处理，本专题不另写本地日期比较，待共享
效力事件登记覆盖 cn_05_060 后绑定，故不在本专题
范围内。

本专题只核上述八条：第1条立法目的；第2条适用
范围与乡村定义；第3条总要求；第5条双层经营
体制与集体所有制经济；第6条城乡融合发展；
第7条乡村文化与中国农民丰收节；第8条粮食
安全；第9条工作机制与规划制度。每项以主体
类别或者适用活动为独立入参门控（第1条以全面
实施乡村振兴战略、第3条以促进乡村振兴为门控），
并列主体、行为与处置逐项独立入参；合取与析取
为强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也
不污染无关结论。第2条第1款五类振兴为并列适用
活动，不要求同时开展，第一项为任一活动触发。
或者关系不建模为同时必然发生，等字列举不穷尽；第2条第2款包括乡镇和村庄等只是举例、不是定义必要条件，第四项独立显示举例情形；第7条第2款只核每年、农历秋分日与已记录节日身份的一致性，不由日期自动识别节日。
结论字段依次为第一至第四项职责或者触发状态；
否定只表示本条该项未触发，不表示其他条文无
相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.GeneralProvisions
open CnLaw CnLaw.Organization

/-- 立法目的、适用定义与总则职责结论：第一至第四项职责或者触发状态。 -/
@[legal_model] structure RuralRevitalizationGeneralOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 1, "1"⟩, "为了全面实施乡村振兴战略，促进农业全面升级、农村全面进步、农民全面发展，加快农业农村现代化，全面建设社会主义现代化国家，制定本法。"⟩
     methods := [.literal]
     conclusion := "为了全面实施乡村振兴战略，促进农业全面升级、农村全面进步、农民全面发展，加快农业农村现代化，全面建设社会主义现代化国家，制定本法。"
     scopeNote := "只核第1条立法目的：第一项为全面实施乡村振兴战略与农业全面升级、农村全面进步、农民全面发展、加快农业农村现代化、全面建设社会主义现代化国家五项目的合取，第二项为全面实施乡村振兴战略与农业全面升级的合取，第三项为全面实施乡村振兴战略与五项目任一的合取，第四项为全面实施乡村振兴战略与全面建设社会主义现代化国家的合取；目的认定为外部事实，否定只表示本条该项未触发，不表示立法目的不存在。"
     externalFacts := ["是否为了全面实施乡村振兴战略", "是否促进农业全面升级", "是否促进农村全面进步", "是否促进农民全面发展", "是否加快农业农村现代化", "是否全面建设社会主义现代化国家"] },
   fun implementStrategy agricultureUpgrade ruralProgress farmersDevelopment modernization modernCountry => ⟨(((((implementStrategy.and agricultureUpgrade).and ruralProgress).and farmersDevelopment).and modernization).and modernCountry), (implementStrategy.and agricultureUpgrade), (implementStrategy.and ((((agricultureUpgrade.or ruralProgress).or farmersDevelopment).or modernization).or modernCountry)), (implementStrategy.and modernCountry)⟩⟩

theorem article1_established :
    article1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article1_gates :
    article1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article1.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article1.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article1_characterization (implementStrategy : FactStatus) (agricultureUpgrade : FactStatus) (ruralProgress : FactStatus) (farmersDevelopment : FactStatus) (modernization : FactStatus) (modernCountry : FactStatus) :
    article1.expected implementStrategy agricultureUpgrade ruralProgress farmersDevelopment modernization modernCountry = ⟨(((((implementStrategy.and agricultureUpgrade).and ruralProgress).and farmersDevelopment).and modernization).and modernCountry), (implementStrategy.and agricultureUpgrade), (implementStrategy.and ((((agricultureUpgrade.or ruralProgress).or farmersDevelopment).or modernization).or modernCountry)), (implementStrategy.and modernCountry)⟩ :=
  rfl


@[legal_model] def article2Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 2, "1"⟩, "全面实施乡村振兴战略，开展促进乡村产业振兴、人才振兴、文化振兴、生态振兴、组织振兴，推进城乡融合发展等活动，适用本法。"⟩
     methods := [.literal]
     conclusion := "全面实施乡村振兴战略，开展促进乡村产业振兴、人才振兴、文化振兴、生态振兴、组织振兴，推进城乡融合发展等活动，适用本法。"
     scopeNote := "只核第2条第1款适用范围：第一项为全面实施乡村振兴战略与促进乡村产业、人才、文化、生态、组织振兴或者推进城乡融合发展等活动任一的合取，第二项为全面实施乡村振兴战略与促进乡村产业振兴的合取，第三项与第一项同为任一活动触发的合取，第四项为全面实施乡村振兴战略与推进城乡融合发展等活动的合取；五类振兴并列独立入参、不要求同时开展，等活动列举不穷尽，活动认定为外部事实。"
     externalFacts := ["是否全面实施乡村振兴战略", "是否开展促进乡村产业振兴活动", "是否开展促进乡村人才振兴活动", "是否开展促进乡村文化振兴活动", "是否开展促进乡村生态振兴活动", "是否开展促进乡村组织振兴活动", "是否开展推进城乡融合发展等活动"] },
   fun implementStrategy industryRevitalization talentRevitalization cultureRevitalization ecologyRevitalization organizationRevitalization urbanRuralIntegration => ⟨(implementStrategy.and (((((industryRevitalization.or talentRevitalization).or cultureRevitalization).or ecologyRevitalization).or organizationRevitalization).or urbanRuralIntegration)), (implementStrategy.and industryRevitalization), (implementStrategy.and (((((industryRevitalization.or talentRevitalization).or cultureRevitalization).or ecologyRevitalization).or organizationRevitalization).or urbanRuralIntegration)), (implementStrategy.and urbanRuralIntegration)⟩⟩

theorem article2Paragraph1_established :
    article2Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article2Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article2Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article2Paragraph1_gates :
    article2Paragraph1.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article2Paragraph1.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article2Paragraph1.expected .established .negated .established .established .established .established .established = ⟨.established, .negated, .established, .established⟩ ∧
    article2Paragraph1.expected .established .established .established .negated .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article2Paragraph1.expected .established .established .established .established .established .established .negated = ⟨.established, .established, .established, .negated⟩ ∧
    article2Paragraph1.expected .established .established .established .established .established .established .undetermined = ⟨.established, .established, .established, .undetermined⟩ ∧
    article2Paragraph1.expected .established .established .negated .negated .negated .negated .negated = ⟨.established, .established, .established, .negated⟩ ∧
    article2Paragraph1.expected .established .negated .negated .negated .negated .negated .established = ⟨.established, .negated, .established, .established⟩ := by
  decide

theorem article2Paragraph1_characterization (implementStrategy : FactStatus) (industryRevitalization : FactStatus) (talentRevitalization : FactStatus) (cultureRevitalization : FactStatus) (ecologyRevitalization : FactStatus) (organizationRevitalization : FactStatus) (urbanRuralIntegration : FactStatus) :
    article2Paragraph1.expected implementStrategy industryRevitalization talentRevitalization cultureRevitalization ecologyRevitalization organizationRevitalization urbanRuralIntegration = ⟨(implementStrategy.and (((((industryRevitalization.or talentRevitalization).or cultureRevitalization).or ecologyRevitalization).or organizationRevitalization).or urbanRuralIntegration)), (implementStrategy.and industryRevitalization), (implementStrategy.and (((((industryRevitalization.or talentRevitalization).or cultureRevitalization).or ecologyRevitalization).or organizationRevitalization).or urbanRuralIntegration)), (implementStrategy.and urbanRuralIntegration)⟩ :=
  rfl


@[legal_model] def article2Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 2, "2"⟩, "本法所称乡村，是指城市建成区以外具有自然、社会、经济特征和生产、生活、生态、文化等多重功能的地域综合体，包括乡镇和村庄等。"⟩
     methods := [.literal]
     conclusion := "本法所称乡村，是指城市建成区以外具有自然、社会、经济特征和生产、生活、生态、文化等多重功能的地域综合体，包括乡镇和村庄等。"
     scopeNote := "只核第2条第2款乡村定义：第一项为地域综合体与城市建成区以外、具有自然社会经济特征、具有生产生活生态文化等多重功能的合取，第二项为地域综合体与城市建成区以外的合取，第三项为地域综合体与三项实质特征任一的合取，第四项为地域综合体与包括乡镇和村庄等这一举例情形的合取；包括乡镇和村庄等只是典型类型举例、不是定义成立的必要条件，仅切换该举例项时第一至第三项不变，第四项独立显示举例情形是否成立；等多重功能不穷尽，特征认定为外部事实。"
     externalFacts := ["是否为地域综合体", "是否在城市建成区以外", "是否具有自然、社会、经济特征", "是否具有生产、生活、生态、文化等多重功能", "是否属于包括乡镇和村庄等举例情形（非定义必要条件）"] },
   fun regionalComplex outsideBuiltUpArea naturalSocialEconomicFeatures multipleFunctions includesTownshipsVillages => ⟨(((regionalComplex.and outsideBuiltUpArea).and naturalSocialEconomicFeatures).and multipleFunctions), (regionalComplex.and outsideBuiltUpArea), (regionalComplex.and ((outsideBuiltUpArea.or naturalSocialEconomicFeatures).or multipleFunctions)), (regionalComplex.and includesTownshipsVillages)⟩⟩

theorem article2Paragraph2_established :
    article2Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article2Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article2Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article2Paragraph2_gates :
    article2Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article2Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article2Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article2Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article2Paragraph2.expected .established .established .established .established .negated = ⟨.established, .established, .established, .negated⟩ ∧
    article2Paragraph2.expected .established .established .established .established .undetermined = ⟨.established, .established, .established, .undetermined⟩ ∧
    article2Paragraph2.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article2Paragraph2.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .negated, .established⟩ := by
  decide

theorem article2Paragraph2_characterization (regionalComplex : FactStatus) (outsideBuiltUpArea : FactStatus) (naturalSocialEconomicFeatures : FactStatus) (multipleFunctions : FactStatus) (includesTownshipsVillages : FactStatus) :
    article2Paragraph2.expected regionalComplex outsideBuiltUpArea naturalSocialEconomicFeatures multipleFunctions includesTownshipsVillages = ⟨(((regionalComplex.and outsideBuiltUpArea).and naturalSocialEconomicFeatures).and multipleFunctions), (regionalComplex.and outsideBuiltUpArea), (regionalComplex.and ((outsideBuiltUpArea.or naturalSocialEconomicFeatures).or multipleFunctions)), (regionalComplex.and includesTownshipsVillages)⟩ :=
  rfl


@[legal_model] def article3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 3, "1"⟩, "促进乡村振兴应当按照产业兴旺、生态宜居、乡风文明、治理有效、生活富裕的总要求，统筹推进农村经济建设、政治建设、文化建设、社会建设、生态文明建设和党的建设，充分发挥乡村在保障农产品供给和粮食安全、保护生态环境、传承发展中华民族优秀传统文化等方面的特有功能。"⟩
     methods := [.literal]
     conclusion := "促进乡村振兴应当按照产业兴旺、生态宜居、乡风文明、治理有效、生活富裕的总要求，统筹推进农村经济建设、政治建设、文化建设、社会建设、生态文明建设和党的建设，充分发挥乡村在保障农产品供给和粮食安全、保护生态环境、传承发展中华民族优秀传统文化等方面的特有功能。"
     scopeNote := "只核第3条总要求：第一项为促进乡村振兴与产业兴旺、生态宜居、乡风文明、治理有效、生活富裕五项总要求、统筹推进农村六项建设、充分发挥乡村特有功能的合取，第二项为促进乡村振兴与产业兴旺的合取，第三项为促进乡村振兴与七项要求任一的合取，第四项为促进乡村振兴与充分发挥乡村特有功能的合取；五项总要求并列独立入参，等方面的特有功能列举不穷尽。"
     externalFacts := ["是否促进乡村振兴", "是否按照产业兴旺的总要求", "是否按照生态宜居的总要求", "是否按照乡风文明的总要求", "是否按照治理有效的总要求", "是否按照生活富裕的总要求", "是否统筹推进农村经济建设、政治建设、文化建设、社会建设、生态文明建设和党的建设", "是否充分发挥乡村在保障农产品供给和粮食安全、保护生态环境、传承发展中华民族优秀传统文化等方面的特有功能"] },
   fun promoteRevitalization prosperousIndustry livableEcology civilizedCustoms effectiveGovernance prosperousLife coordinateConstruction distinctiveFunctions => ⟨(((((((promoteRevitalization.and prosperousIndustry).and livableEcology).and civilizedCustoms).and effectiveGovernance).and prosperousLife).and coordinateConstruction).and distinctiveFunctions), (promoteRevitalization.and prosperousIndustry), (promoteRevitalization.and ((((((prosperousIndustry.or livableEcology).or civilizedCustoms).or effectiveGovernance).or prosperousLife).or coordinateConstruction).or distinctiveFunctions)), (promoteRevitalization.and distinctiveFunctions)⟩⟩

theorem article3_established :
    article3.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article3.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article3_gates :
    article3.expected .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article3.expected .undetermined .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article3.expected .established .negated .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article3.expected .established .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article3.expected .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article3.expected .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article3.expected .established .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article3.expected .established .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article3_characterization (promoteRevitalization : FactStatus) (prosperousIndustry : FactStatus) (livableEcology : FactStatus) (civilizedCustoms : FactStatus) (effectiveGovernance : FactStatus) (prosperousLife : FactStatus) (coordinateConstruction : FactStatus) (distinctiveFunctions : FactStatus) :
    article3.expected promoteRevitalization prosperousIndustry livableEcology civilizedCustoms effectiveGovernance prosperousLife coordinateConstruction distinctiveFunctions = ⟨(((((((promoteRevitalization.and prosperousIndustry).and livableEcology).and civilizedCustoms).and effectiveGovernance).and prosperousLife).and coordinateConstruction).and distinctiveFunctions), (promoteRevitalization.and prosperousIndustry), (promoteRevitalization.and ((((((prosperousIndustry.or livableEcology).or civilizedCustoms).or effectiveGovernance).or prosperousLife).or coordinateConstruction).or distinctiveFunctions)), (promoteRevitalization.and distinctiveFunctions)⟩ :=
  rfl


@[legal_model] def article5 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 5, "1"⟩, "国家巩固和完善以家庭承包经营为基础、统分结合的双层经营体制，发展壮大农村集体所有制经济。"⟩
     methods := [.literal]
     conclusion := "国家巩固和完善以家庭承包经营为基础、统分结合的双层经营体制，发展壮大农村集体所有制经济。"
     scopeNote := "只核第5条：第一项为国家与巩固完善双层经营体制、发展壮大农村集体所有制经济的合取，第二项为国家与巩固完善双层经营体制的合取，第三项为国家与两项任一的合取，第四项为国家与发展壮大农村集体所有制经济的合取；主体类别为独立入参门控。"
     externalFacts := ["主体是否为国家", "是否巩固和完善以家庭承包经营为基础、统分结合的双层经营体制", "是否发展壮大农村集体所有制经济"] },
   fun state twoTierManagementSystem collectiveEconomy => ⟨((state.and twoTierManagementSystem).and collectiveEconomy), (state.and twoTierManagementSystem), (state.and (twoTierManagementSystem.or collectiveEconomy)), (state.and collectiveEconomy)⟩⟩

theorem article5_established :
    article5.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article5.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article5.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article5_gates :
    article5.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article5.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article5.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article5.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article5.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ := by
  decide

theorem article5_characterization (state : FactStatus) (twoTierManagementSystem : FactStatus) (collectiveEconomy : FactStatus) :
    article5.expected state twoTierManagementSystem collectiveEconomy = ⟨((state.and twoTierManagementSystem).and collectiveEconomy), (state.and twoTierManagementSystem), (state.and (twoTierManagementSystem.or collectiveEconomy)), (state.and collectiveEconomy)⟩ :=
  rfl


@[legal_model] def article6 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 6, "1"⟩, "国家建立健全城乡融合发展的体制机制和政策体系，推动城乡要素有序流动、平等交换和公共资源均衡配置，坚持以工补农、以城带乡，推动形成工农互促、城乡互补、协调发展、共同繁荣的新型工农城乡关系。"⟩
     methods := [.literal]
     conclusion := "国家建立健全城乡融合发展的体制机制和政策体系，推动城乡要素有序流动、平等交换和公共资源均衡配置，坚持以工补农、以城带乡，推动形成工农互促、城乡互补、协调发展、共同繁荣的新型工农城乡关系。"
     scopeNote := "只核第6条：第一项为国家与建立健全城乡融合发展体制机制和政策体系、推动城乡要素有序流动平等交换和公共资源均衡配置、坚持以工补农以城带乡、推动形成新型工农城乡关系的合取，第二项为国家与建立健全体制机制和政策体系的合取，第三项为国家与四项任一的合取，第四项为国家与推动形成新型工农城乡关系的合取；主体类别为独立入参门控。"
     externalFacts := ["主体是否为国家", "是否建立健全城乡融合发展的体制机制和政策体系", "是否推动城乡要素有序流动、平等交换和公共资源均衡配置", "是否坚持以工补农、以城带乡", "是否推动形成工农互促、城乡互补、协调发展、共同繁荣的新型工农城乡关系"] },
   fun state integrationInstitutions factorFlow industrySupportsAgriculture newUrbanRuralRelations => ⟨((((state.and integrationInstitutions).and factorFlow).and industrySupportsAgriculture).and newUrbanRuralRelations), (state.and integrationInstitutions), (state.and (((integrationInstitutions.or factorFlow).or industrySupportsAgriculture).or newUrbanRuralRelations)), (state.and newUrbanRuralRelations)⟩⟩

theorem article6_established :
    article6.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article6.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6_gates :
    article6.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article6.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article6.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article6.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article6.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article6.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article6_characterization (state : FactStatus) (integrationInstitutions : FactStatus) (factorFlow : FactStatus) (industrySupportsAgriculture : FactStatus) (newUrbanRuralRelations : FactStatus) :
    article6.expected state integrationInstitutions factorFlow industrySupportsAgriculture newUrbanRuralRelations = ⟨((((state.and integrationInstitutions).and factorFlow).and industrySupportsAgriculture).and newUrbanRuralRelations), (state.and integrationInstitutions), (state.and (((integrationInstitutions.or factorFlow).or industrySupportsAgriculture).or newUrbanRuralRelations)), (state.and newUrbanRuralRelations)⟩ :=
  rfl


@[legal_model] def article7Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 7, "1"⟩, "国家坚持以社会主义核心价值观为引领，大力弘扬民族精神和时代精神，加强乡村优秀传统文化保护和公共文化服务体系建设，繁荣发展乡村文化。"⟩
     methods := [.literal]
     conclusion := "国家坚持以社会主义核心价值观为引领，大力弘扬民族精神和时代精神，加强乡村优秀传统文化保护和公共文化服务体系建设，繁荣发展乡村文化。"
     scopeNote := "只核第7条第1款：第一项为国家与坚持以社会主义核心价值观为引领、大力弘扬民族精神和时代精神、加强乡村优秀传统文化保护和公共文化服务体系建设、繁荣发展乡村文化的合取，第二项为国家与坚持以社会主义核心价值观为引领的合取，第三项为国家与四项任一的合取，第四项为国家与繁荣发展乡村文化的合取；主体类别为独立入参门控。"
     externalFacts := ["主体是否为国家", "是否坚持以社会主义核心价值观为引领", "是否大力弘扬民族精神和时代精神", "是否加强乡村优秀传统文化保护和公共文化服务体系建设", "是否繁荣发展乡村文化"] },
   fun state coreValuesGuidance nationalSpirit traditionalCultureProtection ruralCultureProsperity => ⟨((((state.and coreValuesGuidance).and nationalSpirit).and traditionalCultureProtection).and ruralCultureProsperity), (state.and coreValuesGuidance), (state.and (((coreValuesGuidance.or nationalSpirit).or traditionalCultureProtection).or ruralCultureProsperity)), (state.and ruralCultureProsperity)⟩⟩

theorem article7Paragraph1_established :
    article7Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article7Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article7Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article7Paragraph1_gates :
    article7Paragraph1.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article7Paragraph1.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article7Paragraph1.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article7Paragraph1.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article7Paragraph1.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article7Paragraph1.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article7Paragraph1.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article7Paragraph1.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article7Paragraph1_characterization (state : FactStatus) (coreValuesGuidance : FactStatus) (nationalSpirit : FactStatus) (traditionalCultureProtection : FactStatus) (ruralCultureProsperity : FactStatus) :
    article7Paragraph1.expected state coreValuesGuidance nationalSpirit traditionalCultureProtection ruralCultureProsperity = ⟨((((state.and coreValuesGuidance).and nationalSpirit).and traditionalCultureProtection).and ruralCultureProsperity), (state.and coreValuesGuidance), (state.and (((coreValuesGuidance.or nationalSpirit).or traditionalCultureProtection).or ruralCultureProsperity)), (state.and ruralCultureProsperity)⟩ :=
  rfl


@[legal_model] def article7Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 7, "2"⟩, "每年农历秋分日为中国农民丰收节。"⟩
     methods := [.literal]
     conclusion := "每年农历秋分日为中国农民丰收节。"
     scopeNote := "只核第7条第2款的记录一致性：第一项为每年、农历秋分日与已记录为中国农民丰收节三项的合取，第二项为每年与农历秋分日的合取，第三项为每年与农历秋分日或者已记录节日身份任一的合取，第四项为每年与已记录节日身份的合取；节日身份是外部记录入参，本模型不由日期自动识别节日，节日身份未定时第一、四项保留未定；日期认定为外部事实，不建模历法换算。"
     externalFacts := ["是否每年", "是否为农历秋分日", "是否已记录为中国农民丰收节（外部记录，非由日期推导）"] },
   fun everyYear autumnEquinox harvestFestival => ⟨((everyYear.and autumnEquinox).and harvestFestival), (everyYear.and autumnEquinox), (everyYear.and (autumnEquinox.or harvestFestival)), (everyYear.and harvestFestival)⟩⟩

theorem article7Paragraph2_established :
    article7Paragraph2.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article7Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article7Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article7Paragraph2_gates :
    article7Paragraph2.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article7Paragraph2.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article7Paragraph2.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article7Paragraph2.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article7Paragraph2.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ := by
  decide

theorem article7Paragraph2_characterization (everyYear : FactStatus) (autumnEquinox : FactStatus) (harvestFestival : FactStatus) :
    article7Paragraph2.expected everyYear autumnEquinox harvestFestival = ⟨((everyYear.and autumnEquinox).and harvestFestival), (everyYear.and autumnEquinox), (everyYear.and (autumnEquinox.or harvestFestival)), (everyYear.and harvestFestival)⟩ :=
  rfl


@[legal_model] def article8Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 8, "1"⟩, "国家实施以我为主、立足国内、确保产能、适度进口、科技支撑的粮食安全战略，坚持藏粮于地、藏粮于技，采取措施不断提高粮食综合生产能力，建设国家粮食安全产业带，完善粮食加工、流通、储备体系，确保谷物基本自给、口粮绝对安全，保障国家粮食安全。"⟩
     methods := [.literal]
     conclusion := "国家实施以我为主、立足国内、确保产能、适度进口、科技支撑的粮食安全战略，坚持藏粮于地、藏粮于技，采取措施不断提高粮食综合生产能力，建设国家粮食安全产业带，完善粮食加工、流通、储备体系，确保谷物基本自给、口粮绝对安全，保障国家粮食安全。"
     scopeNote := "只核第8条第1款：第一项为国家与实施粮食安全战略、坚持藏粮于地藏粮于技、不断提高粮食综合生产能力、建设国家粮食安全产业带、完善粮食加工流通储备体系、确保谷物基本自给口粮绝对安全、保障国家粮食安全的合取，第二项为国家与实施粮食安全战略的合取，第三项为国家与七项任一的合取，第四项为国家与保障国家粮食安全的合取；主体类别为独立入参门控，基本自给与绝对安全的认定为外部事实。"
     externalFacts := ["主体是否为国家", "是否实施以我为主、立足国内、确保产能、适度进口、科技支撑的粮食安全战略", "是否坚持藏粮于地、藏粮于技", "是否采取措施不断提高粮食综合生产能力", "是否建设国家粮食安全产业带", "是否完善粮食加工、流通、储备体系", "是否确保谷物基本自给、口粮绝对安全", "是否保障国家粮食安全"] },
   fun state foodSecurityStrategy grainInLandAndTechnology productionCapacity foodSecurityBelt processingCirculationReserves grainSelfSufficiency foodSecurity => ⟨(((((((state.and foodSecurityStrategy).and grainInLandAndTechnology).and productionCapacity).and foodSecurityBelt).and processingCirculationReserves).and grainSelfSufficiency).and foodSecurity), (state.and foodSecurityStrategy), (state.and ((((((foodSecurityStrategy.or grainInLandAndTechnology).or productionCapacity).or foodSecurityBelt).or processingCirculationReserves).or grainSelfSufficiency).or foodSecurity)), (state.and foodSecurity)⟩⟩

theorem article8Paragraph1_established :
    article8Paragraph1.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article8Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article8Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article8Paragraph1_gates :
    article8Paragraph1.expected .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article8Paragraph1.expected .undetermined .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article8Paragraph1.expected .established .negated .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article8Paragraph1.expected .established .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article8Paragraph1.expected .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article8Paragraph1.expected .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article8Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article8Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article8Paragraph1_characterization (state : FactStatus) (foodSecurityStrategy : FactStatus) (grainInLandAndTechnology : FactStatus) (productionCapacity : FactStatus) (foodSecurityBelt : FactStatus) (processingCirculationReserves : FactStatus) (grainSelfSufficiency : FactStatus) (foodSecurity : FactStatus) :
    article8Paragraph1.expected state foodSecurityStrategy grainInLandAndTechnology productionCapacity foodSecurityBelt processingCirculationReserves grainSelfSufficiency foodSecurity = ⟨(((((((state.and foodSecurityStrategy).and grainInLandAndTechnology).and productionCapacity).and foodSecurityBelt).and processingCirculationReserves).and grainSelfSufficiency).and foodSecurity), (state.and foodSecurityStrategy), (state.and ((((((foodSecurityStrategy.or grainInLandAndTechnology).or productionCapacity).or foodSecurityBelt).or processingCirculationReserves).or grainSelfSufficiency).or foodSecurity)), (state.and foodSecurity)⟩ :=
  rfl


@[legal_model] def article8Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 8, "2"⟩, "国家完善粮食加工、储存、运输标准，提高粮食加工出品率和利用率，推动节粮减损。"⟩
     methods := [.literal]
     conclusion := "国家完善粮食加工、储存、运输标准，提高粮食加工出品率和利用率，推动节粮减损。"
     scopeNote := "只核第8条第2款：第一项为国家与完善粮食加工储存运输标准、提高粮食加工出品率和利用率、推动节粮减损的合取，第二项为国家与完善粮食加工储存运输标准的合取，第三项为国家与三项任一的合取，第四项为国家与推动节粮减损的合取；主体类别为独立入参门控。"
     externalFacts := ["主体是否为国家", "是否完善粮食加工、储存、运输标准", "是否提高粮食加工出品率和利用率", "是否推动节粮减损"] },
   fun state grainStandards processingYield grainSaving => ⟨(((state.and grainStandards).and processingYield).and grainSaving), (state.and grainStandards), (state.and ((grainStandards.or processingYield).or grainSaving)), (state.and grainSaving)⟩⟩

theorem article8Paragraph2_established :
    article8Paragraph2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article8Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article8Paragraph2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article8Paragraph2_gates :
    article8Paragraph2.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article8Paragraph2.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article8Paragraph2.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article8Paragraph2.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article8Paragraph2.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article8Paragraph2.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article8Paragraph2.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article8Paragraph2.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article8Paragraph2_characterization (state : FactStatus) (grainStandards : FactStatus) (processingYield : FactStatus) (grainSaving : FactStatus) :
    article8Paragraph2.expected state grainStandards processingYield grainSaving = ⟨(((state.and grainStandards).and processingYield).and grainSaving), (state.and grainStandards), (state.and ((grainStandards.or processingYield).or grainSaving)), (state.and grainSaving)⟩ :=
  rfl


@[legal_model] def article9Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 9, "1"⟩, "国家建立健全中央统筹、省负总责、市县乡抓落实的乡村振兴工作机制。"⟩
     methods := [.literal]
     conclusion := "国家建立健全中央统筹、省负总责、市县乡抓落实的乡村振兴工作机制。"
     scopeNote := "只核第9条第1款：第一项为国家与中央统筹、省负总责、市县乡抓落实的合取，第二项为国家与中央统筹的合取，第三项为国家与三项分工任一的合取，第四项为国家与市县乡抓落实的合取；三项分工并列独立入参，主体类别为独立入参门控。"
     externalFacts := ["主体是否为国家", "是否建立健全中央统筹的乡村振兴工作机制", "是否建立健全省负总责的乡村振兴工作机制", "是否建立健全市县乡抓落实的乡村振兴工作机制"] },
   fun state centralCoordination provincialResponsibility localImplementation => ⟨(((state.and centralCoordination).and provincialResponsibility).and localImplementation), (state.and centralCoordination), (state.and ((centralCoordination.or provincialResponsibility).or localImplementation)), (state.and localImplementation)⟩⟩

theorem article9Paragraph1_established :
    article9Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article9Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article9Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article9Paragraph1_gates :
    article9Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article9Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article9Paragraph1.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article9Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article9Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article9Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article9Paragraph1.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article9Paragraph1.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article9Paragraph1_characterization (state : FactStatus) (centralCoordination : FactStatus) (provincialResponsibility : FactStatus) (localImplementation : FactStatus) :
    article9Paragraph1.expected state centralCoordination provincialResponsibility localImplementation = ⟨(((state.and centralCoordination).and provincialResponsibility).and localImplementation), (state.and centralCoordination), (state.and ((centralCoordination.or provincialResponsibility).or localImplementation)), (state.and localImplementation)⟩ :=
  rfl


@[legal_model] def article9Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 9, "2"⟩, "各级人民政府应当将乡村振兴促进工作纳入国民经济和社会发展规划，并建立乡村振兴考核评价制度、工作年度报告制度和监督检查制度。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当将乡村振兴促进工作纳入国民经济和社会发展规划，并建立乡村振兴考核评价制度、工作年度报告制度和监督检查制度。"
     scopeNote := "只核第9条第2款：第一项为各级人民政府与纳入国民经济和社会发展规划、建立考核评价制度、工作年度报告制度、监督检查制度的合取，第二项为各级人民政府与纳入规划的合取，第三项为各级人民政府与四项任一的合取，第四项为各级人民政府与建立监督检查制度的合取；三项制度并列独立入参，主体类别为独立入参门控。"
     externalFacts := ["主体是否为各级人民政府", "是否将乡村振兴促进工作纳入国民经济和社会发展规划", "是否建立乡村振兴考核评价制度", "是否建立乡村振兴工作年度报告制度", "是否建立乡村振兴监督检查制度"] },
   fun governments includeInPlan assessmentSystem annualReportSystem supervisionSystem => ⟨((((governments.and includeInPlan).and assessmentSystem).and annualReportSystem).and supervisionSystem), (governments.and includeInPlan), (governments.and (((includeInPlan.or assessmentSystem).or annualReportSystem).or supervisionSystem)), (governments.and supervisionSystem)⟩⟩

theorem article9Paragraph2_established :
    article9Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article9Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article9Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article9Paragraph2_gates :
    article9Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article9Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article9Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article9Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article9Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article9Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article9Paragraph2.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article9Paragraph2.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article9Paragraph2_characterization (governments : FactStatus) (includeInPlan : FactStatus) (assessmentSystem : FactStatus) (annualReportSystem : FactStatus) (supervisionSystem : FactStatus) :
    article9Paragraph2.expected governments includeInPlan assessmentSystem annualReportSystem supervisionSystem = ⟨((((governments.and includeInPlan).and assessmentSystem).and annualReportSystem).and supervisionSystem), (governments.and includeInPlan), (governments.and (((includeInPlan.or assessmentSystem).or annualReportSystem).or supervisionSystem)), (governments.and supervisionSystem)⟩ :=
  rfl


end CnLaw.Semantics.Economic.RuralRevitalization.GeneralProvisions

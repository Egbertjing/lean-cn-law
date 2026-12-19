import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第34、35、36、37、39、40条 · 生态保护修复、农业面源污染防治、农村人居环境、农产品投入品禁止与污染防治

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰，其中
第五章生态振兴第38条农村住房已在主干登记，
故本专题不重证第38条；开放PR中第1、2、3、5、6、
7、8、9条专题、第10、11、12、13条专题、第15、16、
17、18条专题、第19条第2款、第20条、第21条
第1、3款、第22、23条专题、第24、25、26、27、28条
专题与第29、30、31、32、33条专题不重叠，Issue中
无乡村振兴促进法专题。本专题接续第五章生态振兴
第34、35、36、37、39、40条全部九款。第74条施行
条款按仓库统一效力事件机制处理，本专题不另写
本地日期比较，待共享效力事件登记覆盖 cn_05_060
后绑定，故不在本专题范围内。

本专题只核上述九款：第34条重要生态系统保护与
美丽乡村；第35条第1款先进种植养殖技术与生态
循环农业、第2款农业面源污染防治与绿色生产生活
消费方式；第36条国土综合整治、生态修复与乡村
生态环境；第37条共建共管共享、农村水系、卫生
厕所、垃圾分类、垃圾污水、无障碍设施、清洁
能源与农村人居环境；第39条农产品生产经营者
禁用与超剂量超范围使用农业投入品的禁止；第40条
第1款限捕禁捕与地下水开采区域划定、第2款向
农用地排放与有毒有害废物用作肥料的禁止、第3款
废旧农膜与包装废弃物回收、秸秆粪污资源化利用与
投饵网箱养殖控制。每项以主体类别为独立入参
门控，并列行为逐项独立入参；合取与析取为强
克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、
也不污染无关结论。等字列举不穷尽。结论字段
依次为第一至第四项职责、合规或者触发状态；
否定只表示本款该项未触发或者合规状态未成立，
不表示其他条文无相应职责或者处罚，见各模型
范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.Ecology
open CnLaw CnLaw.Organization

/-- 生态保护修复、农业面源污染防治、农村人居环境、农产品投入品禁止与污染防治结论：第一至第四项职责、合规或者触发状态。 -/
@[legal_model] structure RuralRevitalizationEcologyOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article34Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 34, "1"⟩, "国家健全重要生态系统保护制度和生态保护补偿机制，实施重要生态系统保护和修复工程，加强乡村生态保护和环境治理，绿化美化乡村环境，建设美丽乡村。"⟩
     methods := [.literal]
     conclusion := "国家健全重要生态系统保护制度和生态保护补偿机制，实施重要生态系统保护和修复工程，加强乡村生态保护和环境治理，绿化美化乡村环境，建设美丽乡村。"
     scopeNote := "只核第34条第1款：第一项为国家与健全重要生态系统保护制度、健全生态保护补偿机制、实施重要生态系统保护和修复工程、加强乡村生态保护和环境治理、绿化美化乡村环境、建设美丽乡村的合取，第二项为国家与健全重要生态系统保护制度的合取，第三项为国家与6项任一的合取，第四项为国家与建设美丽乡村的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否健全重要生态系统保护制度", "是否健全生态保护补偿机制", "是否实施重要生态系统保护和修复工程", "是否加强乡村生态保护和环境治理", "是否绿化美化乡村环境", "是否建设美丽乡村"] },
   fun subject improveEcosystemProtectionSystem improveEcologicalCompensationMechanism implementEcosystemProtectionRestoration strengthenRuralEcologicalProtectionEnvironmentalGovernance greenBeautifyRuralEnvironment buildBeautifulCountryside => ⟨((((((subject.and improveEcosystemProtectionSystem).and improveEcologicalCompensationMechanism).and implementEcosystemProtectionRestoration).and strengthenRuralEcologicalProtectionEnvironmentalGovernance).and greenBeautifyRuralEnvironment).and buildBeautifulCountryside), (subject.and improveEcosystemProtectionSystem), (subject.and (((((improveEcosystemProtectionSystem.or improveEcologicalCompensationMechanism).or implementEcosystemProtectionRestoration).or strengthenRuralEcologicalProtectionEnvironmentalGovernance).or greenBeautifyRuralEnvironment).or buildBeautifulCountryside)), (subject.and buildBeautifulCountryside)⟩⟩


theorem article34Paragraph1_established :
    article34Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article34Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article34Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article34Paragraph1_gates :
    (article34Paragraph1.expected .negated .established .established .established .established .established .established).first = .negated ∧ (article34Paragraph1.expected .negated .established .established .established .established .established .established).third = .negated ∧
    (article34Paragraph1.expected .undetermined .established .established .established .established .established .established).first = .undetermined ∧ (article34Paragraph1.expected .established .negated .established .established .established .established .established).first = .negated ∧
    (article34Paragraph1.expected .established .negated .established .established .established .established .established).third = .established ∧ (article34Paragraph1.expected .established .negated .established .established .established .established .established).second = .negated ∧
    (article34Paragraph1.expected .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article34Paragraph1.expected .established .undetermined .established .established .established .established .established).third = .established ∧
    (article34Paragraph1.expected .established .undetermined .established .established .established .established .established).second = .undetermined ∧ (article34Paragraph1.expected .established .established .negated .negated .negated .negated .negated).first = .negated ∧
    (article34Paragraph1.expected .established .established .negated .negated .negated .negated .negated).third = .established ∧ (article34Paragraph1.expected .established .established .negated .negated .negated .negated .negated).second = .established ∧
    (article34Paragraph1.expected .established .established .negated .established .established .established .established).first = .negated ∧ (article34Paragraph1.expected .established .established .negated .established .established .established .established).third = .established ∧
    (article34Paragraph1.expected .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article34Paragraph1.expected .established .established .undetermined .established .established .established .established).third = .established ∧
    (article34Paragraph1.expected .established .negated .established .negated .negated .negated .negated).first = .negated ∧ (article34Paragraph1.expected .established .negated .established .negated .negated .negated .negated).third = .established ∧
    (article34Paragraph1.expected .established .established .established .negated .established .established .established).first = .negated ∧ (article34Paragraph1.expected .established .established .established .negated .established .established .established).third = .established ∧
    (article34Paragraph1.expected .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article34Paragraph1.expected .established .established .established .undetermined .established .established .established).third = .established ∧
    (article34Paragraph1.expected .established .negated .negated .established .negated .negated .negated).first = .negated ∧ (article34Paragraph1.expected .established .negated .negated .established .negated .negated .negated).third = .established ∧
    (article34Paragraph1.expected .established .established .established .established .negated .established .established).first = .negated ∧ (article34Paragraph1.expected .established .established .established .established .negated .established .established).third = .established ∧
    (article34Paragraph1.expected .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article34Paragraph1.expected .established .established .established .established .undetermined .established .established).third = .established ∧
    (article34Paragraph1.expected .established .negated .negated .negated .established .negated .negated).first = .negated ∧ (article34Paragraph1.expected .established .negated .negated .negated .established .negated .negated).third = .established ∧
    (article34Paragraph1.expected .established .established .established .established .established .negated .established).first = .negated ∧ (article34Paragraph1.expected .established .established .established .established .established .negated .established).third = .established ∧
    (article34Paragraph1.expected .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article34Paragraph1.expected .established .established .established .established .established .undetermined .established).third = .established ∧
    (article34Paragraph1.expected .established .negated .negated .negated .negated .established .negated).first = .negated ∧ (article34Paragraph1.expected .established .negated .negated .negated .negated .established .negated).third = .established ∧
    (article34Paragraph1.expected .established .established .established .established .established .established .negated).first = .negated ∧ (article34Paragraph1.expected .established .established .established .established .established .established .negated).third = .established ∧
    (article34Paragraph1.expected .established .established .established .established .established .established .negated).fourth = .negated ∧ (article34Paragraph1.expected .established .established .established .established .established .established .undetermined).first = .undetermined ∧
    (article34Paragraph1.expected .established .established .established .established .established .established .undetermined).third = .established ∧ (article34Paragraph1.expected .established .established .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article34Paragraph1.expected .established .negated .negated .negated .negated .negated .established).first = .negated ∧ (article34Paragraph1.expected .established .negated .negated .negated .negated .negated .established).third = .established ∧
    (article34Paragraph1.expected .established .negated .negated .negated .negated .negated .established).fourth = .established ∧
    article34Paragraph1.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article34Paragraph1.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article34Paragraph1.expected .established .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article34Paragraph1.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article34Paragraph1.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article34Paragraph1.expected .established .established .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article34Paragraph1.expected .established .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article34Paragraph1_characterization (subject : FactStatus) (improveEcosystemProtectionSystem : FactStatus) (improveEcologicalCompensationMechanism : FactStatus) (implementEcosystemProtectionRestoration : FactStatus) (strengthenRuralEcologicalProtectionEnvironmentalGovernance : FactStatus) (greenBeautifyRuralEnvironment : FactStatus) (buildBeautifulCountryside : FactStatus) :
    article34Paragraph1.expected subject improveEcosystemProtectionSystem improveEcologicalCompensationMechanism implementEcosystemProtectionRestoration strengthenRuralEcologicalProtectionEnvironmentalGovernance greenBeautifyRuralEnvironment buildBeautifulCountryside = ⟨((((((subject.and improveEcosystemProtectionSystem).and improveEcologicalCompensationMechanism).and implementEcosystemProtectionRestoration).and strengthenRuralEcologicalProtectionEnvironmentalGovernance).and greenBeautifyRuralEnvironment).and buildBeautifulCountryside), (subject.and improveEcosystemProtectionSystem), (subject.and (((((improveEcosystemProtectionSystem.or improveEcologicalCompensationMechanism).or implementEcosystemProtectionRestoration).or strengthenRuralEcologicalProtectionEnvironmentalGovernance).or greenBeautifyRuralEnvironment).or buildBeautifulCountryside)), (subject.and buildBeautifulCountryside)⟩ :=
  rfl


@[legal_model] def article35Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 35, "1"⟩, "国家鼓励和支持农业生产者采用节水、节肥、节药、节能等先进的种植养殖技术，推动种养结合、农业资源综合开发，优先发展生态循环农业。"⟩
     methods := [.literal]
     conclusion := "国家鼓励和支持农业生产者采用节水、节肥、节药、节能等先进的种植养殖技术，推动种养结合、农业资源综合开发，优先发展生态循环农业。"
     scopeNote := "只核第35条第1款：第一项为国家与鼓励和支持农业生产者采用节水、节肥、节药、节能等先进的种植养殖技术、推动种养结合、推动农业资源综合开发、优先发展生态循环农业的合取，第二项为国家与鼓励和支持农业生产者采用节水、节肥、节药、节能等先进的种植养殖技术的合取，第三项为国家与4项任一的合取，第四项为国家与优先发展生态循环农业的合取；节水、节肥、节药、节能等先进技术的列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否鼓励和支持农业生产者采用节水、节肥、节药、节能等先进的种植养殖技术", "是否推动种养结合", "是否推动农业资源综合开发", "是否优先发展生态循环农业"] },
   fun subject encourageAdvancedPlantingBreedingTechniques promoteIntegratedPlantingBreeding promoteComprehensiveAgriculturalResourceDevelopment prioritiseEcologicalCircularAgriculture => ⟨((((subject.and encourageAdvancedPlantingBreedingTechniques).and promoteIntegratedPlantingBreeding).and promoteComprehensiveAgriculturalResourceDevelopment).and prioritiseEcologicalCircularAgriculture), (subject.and encourageAdvancedPlantingBreedingTechniques), (subject.and (((encourageAdvancedPlantingBreedingTechniques.or promoteIntegratedPlantingBreeding).or promoteComprehensiveAgriculturalResourceDevelopment).or prioritiseEcologicalCircularAgriculture)), (subject.and prioritiseEcologicalCircularAgriculture)⟩⟩


theorem article35Paragraph1_established :
    article35Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article35Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article35Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article35Paragraph1_gates :
    (article35Paragraph1.expected .negated .established .established .established .established).first = .negated ∧ (article35Paragraph1.expected .negated .established .established .established .established).third = .negated ∧
    (article35Paragraph1.expected .undetermined .established .established .established .established).first = .undetermined ∧ (article35Paragraph1.expected .established .negated .established .established .established).first = .negated ∧
    (article35Paragraph1.expected .established .negated .established .established .established).third = .established ∧ (article35Paragraph1.expected .established .negated .established .established .established).second = .negated ∧
    (article35Paragraph1.expected .established .undetermined .established .established .established).first = .undetermined ∧ (article35Paragraph1.expected .established .undetermined .established .established .established).third = .established ∧
    (article35Paragraph1.expected .established .undetermined .established .established .established).second = .undetermined ∧ (article35Paragraph1.expected .established .established .negated .negated .negated).first = .negated ∧
    (article35Paragraph1.expected .established .established .negated .negated .negated).third = .established ∧ (article35Paragraph1.expected .established .established .negated .negated .negated).second = .established ∧
    (article35Paragraph1.expected .established .established .negated .established .established).first = .negated ∧ (article35Paragraph1.expected .established .established .negated .established .established).third = .established ∧
    (article35Paragraph1.expected .established .established .undetermined .established .established).first = .undetermined ∧ (article35Paragraph1.expected .established .established .undetermined .established .established).third = .established ∧
    (article35Paragraph1.expected .established .negated .established .negated .negated).first = .negated ∧ (article35Paragraph1.expected .established .negated .established .negated .negated).third = .established ∧
    (article35Paragraph1.expected .established .established .established .negated .established).first = .negated ∧ (article35Paragraph1.expected .established .established .established .negated .established).third = .established ∧
    (article35Paragraph1.expected .established .established .established .undetermined .established).first = .undetermined ∧ (article35Paragraph1.expected .established .established .established .undetermined .established).third = .established ∧
    (article35Paragraph1.expected .established .negated .negated .established .negated).first = .negated ∧ (article35Paragraph1.expected .established .negated .negated .established .negated).third = .established ∧
    (article35Paragraph1.expected .established .established .established .established .negated).first = .negated ∧ (article35Paragraph1.expected .established .established .established .established .negated).third = .established ∧
    (article35Paragraph1.expected .established .established .established .established .negated).fourth = .negated ∧ (article35Paragraph1.expected .established .established .established .established .undetermined).first = .undetermined ∧
    (article35Paragraph1.expected .established .established .established .established .undetermined).third = .established ∧ (article35Paragraph1.expected .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article35Paragraph1.expected .established .negated .negated .negated .established).first = .negated ∧ (article35Paragraph1.expected .established .negated .negated .negated .established).third = .established ∧
    (article35Paragraph1.expected .established .negated .negated .negated .established).fourth = .established ∧
    article35Paragraph1.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article35Paragraph1.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article35Paragraph1.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article35Paragraph1.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article35Paragraph1.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article35Paragraph1.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article35Paragraph1.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article35Paragraph1_characterization (subject : FactStatus) (encourageAdvancedPlantingBreedingTechniques : FactStatus) (promoteIntegratedPlantingBreeding : FactStatus) (promoteComprehensiveAgriculturalResourceDevelopment : FactStatus) (prioritiseEcologicalCircularAgriculture : FactStatus) :
    article35Paragraph1.expected subject encourageAdvancedPlantingBreedingTechniques promoteIntegratedPlantingBreeding promoteComprehensiveAgriculturalResourceDevelopment prioritiseEcologicalCircularAgriculture = ⟨((((subject.and encourageAdvancedPlantingBreedingTechniques).and promoteIntegratedPlantingBreeding).and promoteComprehensiveAgriculturalResourceDevelopment).and prioritiseEcologicalCircularAgriculture), (subject.and encourageAdvancedPlantingBreedingTechniques), (subject.and (((encourageAdvancedPlantingBreedingTechniques.or promoteIntegratedPlantingBreeding).or promoteComprehensiveAgriculturalResourceDevelopment).or prioritiseEcologicalCircularAgriculture)), (subject.and prioritiseEcologicalCircularAgriculture)⟩ :=
  rfl


@[legal_model] def article35Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 35, "2"⟩, "各级人民政府应当采取措施加强农业面源污染防治，推进农业投入品减量化、生产清洁化、废弃物资源化、产业模式生态化，引导全社会形成节约适度、绿色低碳、文明健康的生产生活和消费方式。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当采取措施加强农业面源污染防治，推进农业投入品减量化、生产清洁化、废弃物资源化、产业模式生态化，引导全社会形成节约适度、绿色低碳、文明健康的生产生活和消费方式。"
     scopeNote := "只核第35条第2款：第一项为各级人民政府与采取措施加强农业面源污染防治、推进农业投入品减量化、推进生产清洁化、推进废弃物资源化、推进产业模式生态化、引导全社会形成节约适度、绿色低碳、文明健康的生产生活和消费方式的合取，第二项为各级人民政府与采取措施加强农业面源污染防治的合取，第三项为各级人民政府与6项任一的合取，第四项为各级人民政府与引导全社会形成节约适度、绿色低碳、文明健康的生产生活和消费方式的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否采取措施加强农业面源污染防治", "是否推进农业投入品减量化", "是否推进生产清洁化", "是否推进废弃物资源化", "是否推进产业模式生态化", "是否引导全社会形成节约适度、绿色低碳、文明健康的生产生活和消费方式"] },
   fun subject strengthenAgriculturalNonpointPollutionPrevention reduceAgriculturalInputs cleanProduction recycleWaste ecologicalIndustryModel guideGreenLifestyleConsumption => ⟨((((((subject.and strengthenAgriculturalNonpointPollutionPrevention).and reduceAgriculturalInputs).and cleanProduction).and recycleWaste).and ecologicalIndustryModel).and guideGreenLifestyleConsumption), (subject.and strengthenAgriculturalNonpointPollutionPrevention), (subject.and (((((strengthenAgriculturalNonpointPollutionPrevention.or reduceAgriculturalInputs).or cleanProduction).or recycleWaste).or ecologicalIndustryModel).or guideGreenLifestyleConsumption)), (subject.and guideGreenLifestyleConsumption)⟩⟩


theorem article35Paragraph2_established :
    article35Paragraph2.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article35Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article35Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article35Paragraph2_gates :
    (article35Paragraph2.expected .negated .established .established .established .established .established .established).first = .negated ∧ (article35Paragraph2.expected .negated .established .established .established .established .established .established).third = .negated ∧
    (article35Paragraph2.expected .undetermined .established .established .established .established .established .established).first = .undetermined ∧ (article35Paragraph2.expected .established .negated .established .established .established .established .established).first = .negated ∧
    (article35Paragraph2.expected .established .negated .established .established .established .established .established).third = .established ∧ (article35Paragraph2.expected .established .negated .established .established .established .established .established).second = .negated ∧
    (article35Paragraph2.expected .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article35Paragraph2.expected .established .undetermined .established .established .established .established .established).third = .established ∧
    (article35Paragraph2.expected .established .undetermined .established .established .established .established .established).second = .undetermined ∧ (article35Paragraph2.expected .established .established .negated .negated .negated .negated .negated).first = .negated ∧
    (article35Paragraph2.expected .established .established .negated .negated .negated .negated .negated).third = .established ∧ (article35Paragraph2.expected .established .established .negated .negated .negated .negated .negated).second = .established ∧
    (article35Paragraph2.expected .established .established .negated .established .established .established .established).first = .negated ∧ (article35Paragraph2.expected .established .established .negated .established .established .established .established).third = .established ∧
    (article35Paragraph2.expected .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article35Paragraph2.expected .established .established .undetermined .established .established .established .established).third = .established ∧
    (article35Paragraph2.expected .established .negated .established .negated .negated .negated .negated).first = .negated ∧ (article35Paragraph2.expected .established .negated .established .negated .negated .negated .negated).third = .established ∧
    (article35Paragraph2.expected .established .established .established .negated .established .established .established).first = .negated ∧ (article35Paragraph2.expected .established .established .established .negated .established .established .established).third = .established ∧
    (article35Paragraph2.expected .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article35Paragraph2.expected .established .established .established .undetermined .established .established .established).third = .established ∧
    (article35Paragraph2.expected .established .negated .negated .established .negated .negated .negated).first = .negated ∧ (article35Paragraph2.expected .established .negated .negated .established .negated .negated .negated).third = .established ∧
    (article35Paragraph2.expected .established .established .established .established .negated .established .established).first = .negated ∧ (article35Paragraph2.expected .established .established .established .established .negated .established .established).third = .established ∧
    (article35Paragraph2.expected .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article35Paragraph2.expected .established .established .established .established .undetermined .established .established).third = .established ∧
    (article35Paragraph2.expected .established .negated .negated .negated .established .negated .negated).first = .negated ∧ (article35Paragraph2.expected .established .negated .negated .negated .established .negated .negated).third = .established ∧
    (article35Paragraph2.expected .established .established .established .established .established .negated .established).first = .negated ∧ (article35Paragraph2.expected .established .established .established .established .established .negated .established).third = .established ∧
    (article35Paragraph2.expected .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article35Paragraph2.expected .established .established .established .established .established .undetermined .established).third = .established ∧
    (article35Paragraph2.expected .established .negated .negated .negated .negated .established .negated).first = .negated ∧ (article35Paragraph2.expected .established .negated .negated .negated .negated .established .negated).third = .established ∧
    (article35Paragraph2.expected .established .established .established .established .established .established .negated).first = .negated ∧ (article35Paragraph2.expected .established .established .established .established .established .established .negated).third = .established ∧
    (article35Paragraph2.expected .established .established .established .established .established .established .negated).fourth = .negated ∧ (article35Paragraph2.expected .established .established .established .established .established .established .undetermined).first = .undetermined ∧
    (article35Paragraph2.expected .established .established .established .established .established .established .undetermined).third = .established ∧ (article35Paragraph2.expected .established .established .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article35Paragraph2.expected .established .negated .negated .negated .negated .negated .established).first = .negated ∧ (article35Paragraph2.expected .established .negated .negated .negated .negated .negated .established).third = .established ∧
    (article35Paragraph2.expected .established .negated .negated .negated .negated .negated .established).fourth = .established ∧
    article35Paragraph2.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article35Paragraph2.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article35Paragraph2.expected .established .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article35Paragraph2.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article35Paragraph2.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article35Paragraph2.expected .established .established .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article35Paragraph2.expected .established .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article35Paragraph2_characterization (subject : FactStatus) (strengthenAgriculturalNonpointPollutionPrevention : FactStatus) (reduceAgriculturalInputs : FactStatus) (cleanProduction : FactStatus) (recycleWaste : FactStatus) (ecologicalIndustryModel : FactStatus) (guideGreenLifestyleConsumption : FactStatus) :
    article35Paragraph2.expected subject strengthenAgriculturalNonpointPollutionPrevention reduceAgriculturalInputs cleanProduction recycleWaste ecologicalIndustryModel guideGreenLifestyleConsumption = ⟨((((((subject.and strengthenAgriculturalNonpointPollutionPrevention).and reduceAgriculturalInputs).and cleanProduction).and recycleWaste).and ecologicalIndustryModel).and guideGreenLifestyleConsumption), (subject.and strengthenAgriculturalNonpointPollutionPrevention), (subject.and (((((strengthenAgriculturalNonpointPollutionPrevention.or reduceAgriculturalInputs).or cleanProduction).or recycleWaste).or ecologicalIndustryModel).or guideGreenLifestyleConsumption)), (subject.and guideGreenLifestyleConsumption)⟩ :=
  rfl


@[legal_model] def article36Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 36, "1"⟩, "各级人民政府应当实施国土综合整治和生态修复，加强森林、草原、湿地等保护修复，开展荒漠化、石漠化、水土流失综合治理，改善乡村生态环境。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当实施国土综合整治和生态修复，加强森林、草原、湿地等保护修复，开展荒漠化、石漠化、水土流失综合治理，改善乡村生态环境。"
     scopeNote := "只核第36条第1款：第一项为各级人民政府与实施国土综合整治、实施生态修复、加强森林、草原、湿地等保护修复、开展荒漠化、石漠化、水土流失综合治理、改善乡村生态环境的合取，第二项为各级人民政府与实施国土综合整治的合取，第三项为各级人民政府与5项任一的合取，第四项为各级人民政府与改善乡村生态环境的合取；森林、草原、湿地等保护修复对象的列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否实施国土综合整治", "是否实施生态修复", "是否加强森林、草原、湿地等保护修复", "是否开展荒漠化、石漠化、水土流失综合治理", "是否改善乡村生态环境"] },
   fun subject implementComprehensiveLandRemediation implementEcologicalRestoration protectRestoreForestGrasslandWetland combatDesertificationRockyDesertificationSoilErosion improveRuralEcologicalEnvironment => ⟨(((((subject.and implementComprehensiveLandRemediation).and implementEcologicalRestoration).and protectRestoreForestGrasslandWetland).and combatDesertificationRockyDesertificationSoilErosion).and improveRuralEcologicalEnvironment), (subject.and implementComprehensiveLandRemediation), (subject.and ((((implementComprehensiveLandRemediation.or implementEcologicalRestoration).or protectRestoreForestGrasslandWetland).or combatDesertificationRockyDesertificationSoilErosion).or improveRuralEcologicalEnvironment)), (subject.and improveRuralEcologicalEnvironment)⟩⟩


theorem article36Paragraph1_established :
    article36Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article36Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article36Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article36Paragraph1_gates :
    (article36Paragraph1.expected .negated .established .established .established .established .established).first = .negated ∧ (article36Paragraph1.expected .negated .established .established .established .established .established).third = .negated ∧
    (article36Paragraph1.expected .undetermined .established .established .established .established .established).first = .undetermined ∧ (article36Paragraph1.expected .established .negated .established .established .established .established).first = .negated ∧
    (article36Paragraph1.expected .established .negated .established .established .established .established).third = .established ∧ (article36Paragraph1.expected .established .negated .established .established .established .established).second = .negated ∧
    (article36Paragraph1.expected .established .undetermined .established .established .established .established).first = .undetermined ∧ (article36Paragraph1.expected .established .undetermined .established .established .established .established).third = .established ∧
    (article36Paragraph1.expected .established .undetermined .established .established .established .established).second = .undetermined ∧ (article36Paragraph1.expected .established .established .negated .negated .negated .negated).first = .negated ∧
    (article36Paragraph1.expected .established .established .negated .negated .negated .negated).third = .established ∧ (article36Paragraph1.expected .established .established .negated .negated .negated .negated).second = .established ∧
    (article36Paragraph1.expected .established .established .negated .established .established .established).first = .negated ∧ (article36Paragraph1.expected .established .established .negated .established .established .established).third = .established ∧
    (article36Paragraph1.expected .established .established .undetermined .established .established .established).first = .undetermined ∧ (article36Paragraph1.expected .established .established .undetermined .established .established .established).third = .established ∧
    (article36Paragraph1.expected .established .negated .established .negated .negated .negated).first = .negated ∧ (article36Paragraph1.expected .established .negated .established .negated .negated .negated).third = .established ∧
    (article36Paragraph1.expected .established .established .established .negated .established .established).first = .negated ∧ (article36Paragraph1.expected .established .established .established .negated .established .established).third = .established ∧
    (article36Paragraph1.expected .established .established .established .undetermined .established .established).first = .undetermined ∧ (article36Paragraph1.expected .established .established .established .undetermined .established .established).third = .established ∧
    (article36Paragraph1.expected .established .negated .negated .established .negated .negated).first = .negated ∧ (article36Paragraph1.expected .established .negated .negated .established .negated .negated).third = .established ∧
    (article36Paragraph1.expected .established .established .established .established .negated .established).first = .negated ∧ (article36Paragraph1.expected .established .established .established .established .negated .established).third = .established ∧
    (article36Paragraph1.expected .established .established .established .established .undetermined .established).first = .undetermined ∧ (article36Paragraph1.expected .established .established .established .established .undetermined .established).third = .established ∧
    (article36Paragraph1.expected .established .negated .negated .negated .established .negated).first = .negated ∧ (article36Paragraph1.expected .established .negated .negated .negated .established .negated).third = .established ∧
    (article36Paragraph1.expected .established .established .established .established .established .negated).first = .negated ∧ (article36Paragraph1.expected .established .established .established .established .established .negated).third = .established ∧
    (article36Paragraph1.expected .established .established .established .established .established .negated).fourth = .negated ∧ (article36Paragraph1.expected .established .established .established .established .established .undetermined).first = .undetermined ∧
    (article36Paragraph1.expected .established .established .established .established .established .undetermined).third = .established ∧ (article36Paragraph1.expected .established .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article36Paragraph1.expected .established .negated .negated .negated .negated .established).first = .negated ∧ (article36Paragraph1.expected .established .negated .negated .negated .negated .established).third = .established ∧
    (article36Paragraph1.expected .established .negated .negated .negated .negated .established).fourth = .established ∧
    article36Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article36Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article36Paragraph1.expected .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article36Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article36Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article36Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article36Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article36Paragraph1_characterization (subject : FactStatus) (implementComprehensiveLandRemediation : FactStatus) (implementEcologicalRestoration : FactStatus) (protectRestoreForestGrasslandWetland : FactStatus) (combatDesertificationRockyDesertificationSoilErosion : FactStatus) (improveRuralEcologicalEnvironment : FactStatus) :
    article36Paragraph1.expected subject implementComprehensiveLandRemediation implementEcologicalRestoration protectRestoreForestGrasslandWetland combatDesertificationRockyDesertificationSoilErosion improveRuralEcologicalEnvironment = ⟨(((((subject.and implementComprehensiveLandRemediation).and implementEcologicalRestoration).and protectRestoreForestGrasslandWetland).and combatDesertificationRockyDesertificationSoilErosion).and improveRuralEcologicalEnvironment), (subject.and implementComprehensiveLandRemediation), (subject.and ((((implementComprehensiveLandRemediation.or implementEcologicalRestoration).or protectRestoreForestGrasslandWetland).or combatDesertificationRockyDesertificationSoilErosion).or improveRuralEcologicalEnvironment)), (subject.and improveRuralEcologicalEnvironment)⟩ :=
  rfl


@[legal_model] def article37Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 37, "1"⟩, "各级人民政府应当建立政府、村级组织、企业、农民等各方面参与的共建共管共享机制，综合整治农村水系，因地制宜推广卫生厕所和简便易行的垃圾分类，治理农村垃圾和污水，加强乡村无障碍设施建设，鼓励和支持使用清洁能源、可再生能源，持续改善农村人居环境。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当建立政府、村级组织、企业、农民等各方面参与的共建共管共享机制，综合整治农村水系，因地制宜推广卫生厕所和简便易行的垃圾分类，治理农村垃圾和污水，加强乡村无障碍设施建设，鼓励和支持使用清洁能源、可再生能源，持续改善农村人居环境。"
     scopeNote := "只核第37条第1款：第一项为各级人民政府与建立政府、村级组织、企业、农民等各方面参与的共建共管共享机制、综合整治农村水系、因地制宜推广卫生厕所、因地制宜推广简便易行的垃圾分类、治理农村垃圾、治理农村污水、加强乡村无障碍设施建设、鼓励和支持使用清洁能源、可再生能源、持续改善农村人居环境的合取，第二项为各级人民政府与建立政府、村级组织、企业、农民等各方面参与的共建共管共享机制的合取，第三项为各级人民政府与9项任一的合取，第四项为各级人民政府与持续改善农村人居环境的合取；政府、村级组织、企业、农民等参与方面的列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否建立政府、村级组织、企业、农民等各方面参与的共建共管共享机制", "是否综合整治农村水系", "是否因地制宜推广卫生厕所", "是否因地制宜推广简便易行的垃圾分类", "是否治理农村垃圾", "是否治理农村污水", "是否加强乡村无障碍设施建设", "是否鼓励和支持使用清洁能源、可再生能源", "是否持续改善农村人居环境"] },
   fun subject establishCoConstructionMechanism remediateRuralWaterSystems promoteSanitaryToilets promoteWasteSorting treatRuralWaste treatRuralSewage strengthenBarrierFreeFacilities encourageCleanRenewableEnergy improveRuralLivingEnvironment => ⟨(((((((((subject.and establishCoConstructionMechanism).and remediateRuralWaterSystems).and promoteSanitaryToilets).and promoteWasteSorting).and treatRuralWaste).and treatRuralSewage).and strengthenBarrierFreeFacilities).and encourageCleanRenewableEnergy).and improveRuralLivingEnvironment), (subject.and establishCoConstructionMechanism), (subject.and ((((((((establishCoConstructionMechanism.or remediateRuralWaterSystems).or promoteSanitaryToilets).or promoteWasteSorting).or treatRuralWaste).or treatRuralSewage).or strengthenBarrierFreeFacilities).or encourageCleanRenewableEnergy).or improveRuralLivingEnvironment)), (subject.and improveRuralLivingEnvironment)⟩⟩


theorem article37Paragraph1_established :
    article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article37Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article37Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article37Paragraph1_gates :
    (article37Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established).first = .negated ∧ (article37Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established).third = .negated ∧
    (article37Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established).first = .undetermined ∧ (article37Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established).first = .negated ∧
    (article37Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established).third = .established ∧ (article37Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established).second = .negated ∧
    (article37Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established).first = .undetermined ∧ (article37Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established).second = .undetermined ∧ (article37Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧
    (article37Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated).third = .established ∧ (article37Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated).second = .established ∧
    (article37Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established).first = .negated ∧ (article37Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .established .undetermined .established .established .established .established .established .established .established).first = .undetermined ∧ (article37Paragraph1.expected .established .established .undetermined .established .established .established .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .negated .established .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article37Paragraph1.expected .established .negated .established .negated .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article37Paragraph1.expected .established .established .established .negated .established .established .established .established .established .established).first = .negated ∧ (article37Paragraph1.expected .established .established .established .negated .established .established .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .established .established .undetermined .established .established .established .established .established .established).first = .undetermined ∧ (article37Paragraph1.expected .established .established .established .undetermined .established .established .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .negated .negated .established .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article37Paragraph1.expected .established .negated .negated .established .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .negated .established .established .established .established .established).first = .negated ∧ (article37Paragraph1.expected .established .established .established .established .negated .established .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article37Paragraph1.expected .established .established .established .established .undetermined .established .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .negated .negated .negated .established .negated .negated .negated .negated .negated).first = .negated ∧ (article37Paragraph1.expected .established .negated .negated .negated .established .negated .negated .negated .negated .negated).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .negated .established .established .established .established).first = .negated ∧ (article37Paragraph1.expected .established .established .established .established .established .negated .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article37Paragraph1.expected .established .established .established .established .established .undetermined .established .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .negated .negated .negated .negated .established .negated .negated .negated .negated).first = .negated ∧ (article37Paragraph1.expected .established .negated .negated .negated .negated .established .negated .negated .negated .negated).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .negated .established .established .established).first = .negated ∧ (article37Paragraph1.expected .established .established .established .established .established .established .negated .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article37Paragraph1.expected .established .established .established .established .established .established .undetermined .established .established .established).third = .established ∧
    (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .established .negated .negated .negated).first = .negated ∧ (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .established .negated .negated .negated).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .established .negated .established .established).first = .negated ∧ (article37Paragraph1.expected .established .established .established .established .established .established .established .negated .established .established).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article37Paragraph1.expected .established .established .established .established .established .established .established .undetermined .established .established).third = .established ∧
    (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established .negated .negated).first = .negated ∧ (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established .negated .negated).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .established .established .negated .established).first = .negated ∧ (article37Paragraph1.expected .established .established .established .established .established .established .established .established .negated .established).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article37Paragraph1.expected .established .established .established .established .established .established .established .established .undetermined .established).third = .established ∧
    (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .established .negated).first = .negated ∧ (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .established .negated).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated).first = .negated ∧ (article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated).third = .established ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated).fourth = .negated ∧ (article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined).first = .undetermined ∧
    (article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined).third = .established ∧ (article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established).first = .negated ∧ (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established).third = .established ∧
    (article37Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established).fourth = .established ∧
    article37Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article37Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article37Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article37Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article37Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article37Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide


theorem article37Paragraph1_characterization (subject : FactStatus) (establishCoConstructionMechanism : FactStatus) (remediateRuralWaterSystems : FactStatus) (promoteSanitaryToilets : FactStatus) (promoteWasteSorting : FactStatus) (treatRuralWaste : FactStatus) (treatRuralSewage : FactStatus) (strengthenBarrierFreeFacilities : FactStatus) (encourageCleanRenewableEnergy : FactStatus) (improveRuralLivingEnvironment : FactStatus) :
    article37Paragraph1.expected subject establishCoConstructionMechanism remediateRuralWaterSystems promoteSanitaryToilets promoteWasteSorting treatRuralWaste treatRuralSewage strengthenBarrierFreeFacilities encourageCleanRenewableEnergy improveRuralLivingEnvironment = ⟨(((((((((subject.and establishCoConstructionMechanism).and remediateRuralWaterSystems).and promoteSanitaryToilets).and promoteWasteSorting).and treatRuralWaste).and treatRuralSewage).and strengthenBarrierFreeFacilities).and encourageCleanRenewableEnergy).and improveRuralLivingEnvironment), (subject.and establishCoConstructionMechanism), (subject.and ((((((((establishCoConstructionMechanism.or remediateRuralWaterSystems).or promoteSanitaryToilets).or promoteWasteSorting).or treatRuralWaste).or treatRuralSewage).or strengthenBarrierFreeFacilities).or encourageCleanRenewableEnergy).or improveRuralLivingEnvironment)), (subject.and improveRuralLivingEnvironment)⟩ :=
  rfl


@[legal_model] def article39Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 39, "1"⟩, "农产品生产经营者不得使用国家禁用的农药、兽药或者其他有毒有害物质，不得违反农产品质量安全标准和国家有关规定超剂量、超范围使用农药、兽药、肥料、饲料添加剂等农业投入品。"⟩
     methods := [.literal]
     conclusion := "农产品生产经营者不得使用国家禁用的农药、兽药或者其他有毒有害物质，不得违反农产品质量安全标准和国家有关规定超剂量、超范围使用农药、兽药、肥料、饲料添加剂等农业投入品。"
     scopeNote := "只核第39条第1款：第一项为农产品生产经营者与未使用国家禁用的农药、兽药或者其他有毒有害物质、未违反农产品质量安全标准和国家有关规定超剂量、超范围使用农药、兽药、肥料、饲料添加剂等农业投入品的合取，第二项为农产品生产经营者与未使用国家禁用的农药、兽药或者其他有毒有害物质的合取，第三项为农产品生产经营者与2项任一的合取，第四项为农产品生产经营者与未违反农产品质量安全标准和国家有关规定超剂量、超范围使用农药、兽药、肥料、饲料添加剂等农业投入品的合取；两项均为禁止性规定的合规状态：成立表示未实施被禁止行为，否定表示实施被禁止行为，未定保留未定；农药、兽药、肥料、饲料添加剂等农业投入品的列举不穷尽；本款未规定处罚后果，输出不含处罚结论；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为农产品生产经营者", "是否未使用国家禁用的农药、兽药或者其他有毒有害物质", "是否未违反农产品质量安全标准和国家有关规定超剂量、超范围使用农药、兽药、肥料、饲料添加剂等农业投入品"] },
   fun subject notUseBannedSubstances notExceedInputUse => ⟨((subject.and notUseBannedSubstances).and notExceedInputUse), (subject.and notUseBannedSubstances), (subject.and (notUseBannedSubstances.or notExceedInputUse)), (subject.and notExceedInputUse)⟩⟩


theorem article39Paragraph1_established :
    article39Paragraph1.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article39Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article39Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article39Paragraph1_gates :
    (article39Paragraph1.expected .negated .established .established).first = .negated ∧ (article39Paragraph1.expected .negated .established .established).third = .negated ∧
    (article39Paragraph1.expected .undetermined .established .established).first = .undetermined ∧ (article39Paragraph1.expected .established .negated .established).first = .negated ∧
    (article39Paragraph1.expected .established .negated .established).third = .established ∧ (article39Paragraph1.expected .established .negated .established).second = .negated ∧
    (article39Paragraph1.expected .established .undetermined .established).first = .undetermined ∧ (article39Paragraph1.expected .established .undetermined .established).third = .established ∧
    (article39Paragraph1.expected .established .undetermined .established).second = .undetermined ∧ (article39Paragraph1.expected .established .established .negated).first = .negated ∧
    (article39Paragraph1.expected .established .established .negated).third = .established ∧ (article39Paragraph1.expected .established .established .negated).second = .established ∧
    (article39Paragraph1.expected .established .established .negated).first = .negated ∧ (article39Paragraph1.expected .established .established .negated).third = .established ∧
    (article39Paragraph1.expected .established .established .negated).fourth = .negated ∧ (article39Paragraph1.expected .established .established .undetermined).first = .undetermined ∧
    (article39Paragraph1.expected .established .established .undetermined).third = .established ∧ (article39Paragraph1.expected .established .established .undetermined).fourth = .undetermined ∧
    (article39Paragraph1.expected .established .negated .established).first = .negated ∧ (article39Paragraph1.expected .established .negated .established).third = .established ∧
    (article39Paragraph1.expected .established .negated .established).fourth = .established ∧
    article39Paragraph1.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article39Paragraph1.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article39Paragraph1.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article39Paragraph1.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article39Paragraph1.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article39Paragraph1.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article39Paragraph1.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article39Paragraph1_characterization (subject : FactStatus) (notUseBannedSubstances : FactStatus) (notExceedInputUse : FactStatus) :
    article39Paragraph1.expected subject notUseBannedSubstances notExceedInputUse = ⟨((subject.and notUseBannedSubstances).and notExceedInputUse), (subject.and notUseBannedSubstances), (subject.and (notUseBannedSubstances.or notExceedInputUse)), (subject.and notExceedInputUse)⟩ :=
  rfl


@[legal_model] def article40Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 40, "1"⟩, "县级以上人民政府及其有关部门依法划定江河湖海限捕、禁捕的时间和区域，并可以根据地下水超采情况，划定禁止、限制开采地下水区域。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府及其有关部门依法划定江河湖海限捕、禁捕的时间和区域，并可以根据地下水超采情况，划定禁止、限制开采地下水区域。"
     scopeNote := "只核第40条第1款：第一项为县级以上人民政府及其有关部门与依法划定江河湖海限捕、禁捕的时间和区域、根据地下水超采情况划定禁止、限制开采地下水区域的合取，第二项为县级以上人民政府及其有关部门与依法划定江河湖海限捕、禁捕的时间和区域的合取，第三项为县级以上人民政府及其有关部门与2项任一的合取，第四项为县级以上人民政府及其有关部门与根据地下水超采情况划定禁止、限制开采地下水区域的合取；第二个行为（第四输出）为可以根据地下水超采情况行使的裁量划定：合取输出（第一输出）只表示两项均已确立，不表示该第二个行为在未行使裁量时构成义务违反；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为县级以上人民政府及其有关部门", "是否依法划定江河湖海限捕、禁捕的时间和区域", "是否根据地下水超采情况划定禁止、限制开采地下水区域"] },
   fun subject designateFishingRestrictions designateGroundwaterRestrictions => ⟨((subject.and designateFishingRestrictions).and designateGroundwaterRestrictions), (subject.and designateFishingRestrictions), (subject.and (designateFishingRestrictions.or designateGroundwaterRestrictions)), (subject.and designateGroundwaterRestrictions)⟩⟩


theorem article40Paragraph1_established :
    article40Paragraph1.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article40Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article40Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article40Paragraph1_gates :
    (article40Paragraph1.expected .negated .established .established).first = .negated ∧ (article40Paragraph1.expected .negated .established .established).third = .negated ∧
    (article40Paragraph1.expected .undetermined .established .established).first = .undetermined ∧ (article40Paragraph1.expected .established .negated .established).first = .negated ∧
    (article40Paragraph1.expected .established .negated .established).third = .established ∧ (article40Paragraph1.expected .established .negated .established).second = .negated ∧
    (article40Paragraph1.expected .established .undetermined .established).first = .undetermined ∧ (article40Paragraph1.expected .established .undetermined .established).third = .established ∧
    (article40Paragraph1.expected .established .undetermined .established).second = .undetermined ∧ (article40Paragraph1.expected .established .established .negated).first = .negated ∧
    (article40Paragraph1.expected .established .established .negated).third = .established ∧ (article40Paragraph1.expected .established .established .negated).second = .established ∧
    (article40Paragraph1.expected .established .established .negated).first = .negated ∧ (article40Paragraph1.expected .established .established .negated).third = .established ∧
    (article40Paragraph1.expected .established .established .negated).fourth = .negated ∧ (article40Paragraph1.expected .established .established .undetermined).first = .undetermined ∧
    (article40Paragraph1.expected .established .established .undetermined).third = .established ∧ (article40Paragraph1.expected .established .established .undetermined).fourth = .undetermined ∧
    (article40Paragraph1.expected .established .negated .established).first = .negated ∧ (article40Paragraph1.expected .established .negated .established).third = .established ∧
    (article40Paragraph1.expected .established .negated .established).fourth = .established ∧
    article40Paragraph1.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article40Paragraph1.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article40Paragraph1.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article40Paragraph1.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article40Paragraph1.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article40Paragraph1.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article40Paragraph1.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article40Paragraph1_characterization (subject : FactStatus) (designateFishingRestrictions : FactStatus) (designateGroundwaterRestrictions : FactStatus) :
    article40Paragraph1.expected subject designateFishingRestrictions designateGroundwaterRestrictions = ⟨((subject.and designateFishingRestrictions).and designateGroundwaterRestrictions), (subject.and designateFishingRestrictions), (subject.and (designateFishingRestrictions.or designateGroundwaterRestrictions)), (subject.and designateGroundwaterRestrictions)⟩ :=
  rfl


@[legal_model] def article40Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 40, "2"⟩, "禁止向农用地排放重金属或者其他有毒有害物质含量超标的污水、污泥，以及可能造成土壤污染的清淤底泥、尾矿、矿渣等；禁止将有毒有害废物用作肥料或者用于造田和土地复垦。"⟩
     methods := [.literal]
     conclusion := "禁止向农用地排放重金属或者其他有毒有害物质含量超标的污水、污泥，以及可能造成土壤污染的清淤底泥、尾矿、矿渣等；禁止将有毒有害废物用作肥料或者用于造田和土地复垦。"
     scopeNote := "只核第40条第2款：第一项为相关行为主体与未向农用地排放重金属或者其他有毒有害物质含量超标的污水、污泥，以及可能造成土壤污染的清淤底泥、尾矿、矿渣等、未将有毒有害废物用作肥料或者用于造田和土地复垦的合取，第二项为相关行为主体与未向农用地排放重金属或者其他有毒有害物质含量超标的污水、污泥，以及可能造成土壤污染的清淤底泥、尾矿、矿渣等的合取，第三项为相关行为主体与2项任一的合取，第四项为相关行为主体与未将有毒有害废物用作肥料或者用于造田和土地复垦的合取；本款未明示特定主体类别，主体入参只限定为相关行为主体，不虚构特定机关或者经营者类别；两项均为禁止性规定的合规状态：成立表示未实施被禁止行为，否定表示实施被禁止行为，未定保留未定；清淤底泥、尾矿、矿渣等的列举不穷尽；本款未规定处罚后果，输出不含处罚结论；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为相关行为主体", "是否未向农用地排放重金属或者其他有毒有害物质含量超标的污水、污泥，以及可能造成土壤污染的清淤底泥、尾矿、矿渣等", "是否未将有毒有害废物用作肥料或者用于造田和土地复垦"] },
   fun subject notDischargePollutedWaterSludge notUseToxicWasteAsFertiliser => ⟨((subject.and notDischargePollutedWaterSludge).and notUseToxicWasteAsFertiliser), (subject.and notDischargePollutedWaterSludge), (subject.and (notDischargePollutedWaterSludge.or notUseToxicWasteAsFertiliser)), (subject.and notUseToxicWasteAsFertiliser)⟩⟩


theorem article40Paragraph2_established :
    article40Paragraph2.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article40Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article40Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article40Paragraph2_gates :
    (article40Paragraph2.expected .negated .established .established).first = .negated ∧ (article40Paragraph2.expected .negated .established .established).third = .negated ∧
    (article40Paragraph2.expected .undetermined .established .established).first = .undetermined ∧ (article40Paragraph2.expected .established .negated .established).first = .negated ∧
    (article40Paragraph2.expected .established .negated .established).third = .established ∧ (article40Paragraph2.expected .established .negated .established).second = .negated ∧
    (article40Paragraph2.expected .established .undetermined .established).first = .undetermined ∧ (article40Paragraph2.expected .established .undetermined .established).third = .established ∧
    (article40Paragraph2.expected .established .undetermined .established).second = .undetermined ∧ (article40Paragraph2.expected .established .established .negated).first = .negated ∧
    (article40Paragraph2.expected .established .established .negated).third = .established ∧ (article40Paragraph2.expected .established .established .negated).second = .established ∧
    (article40Paragraph2.expected .established .established .negated).first = .negated ∧ (article40Paragraph2.expected .established .established .negated).third = .established ∧
    (article40Paragraph2.expected .established .established .negated).fourth = .negated ∧ (article40Paragraph2.expected .established .established .undetermined).first = .undetermined ∧
    (article40Paragraph2.expected .established .established .undetermined).third = .established ∧ (article40Paragraph2.expected .established .established .undetermined).fourth = .undetermined ∧
    (article40Paragraph2.expected .established .negated .established).first = .negated ∧ (article40Paragraph2.expected .established .negated .established).third = .established ∧
    (article40Paragraph2.expected .established .negated .established).fourth = .established ∧
    article40Paragraph2.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article40Paragraph2.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article40Paragraph2.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article40Paragraph2.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article40Paragraph2.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article40Paragraph2.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article40Paragraph2.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article40Paragraph2_characterization (subject : FactStatus) (notDischargePollutedWaterSludge : FactStatus) (notUseToxicWasteAsFertiliser : FactStatus) :
    article40Paragraph2.expected subject notDischargePollutedWaterSludge notUseToxicWasteAsFertiliser = ⟨((subject.and notDischargePollutedWaterSludge).and notUseToxicWasteAsFertiliser), (subject.and notDischargePollutedWaterSludge), (subject.and (notDischargePollutedWaterSludge.or notUseToxicWasteAsFertiliser)), (subject.and notUseToxicWasteAsFertiliser)⟩ :=
  rfl


@[legal_model] def article40Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationEcologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 40, "3"⟩, "地方各级人民政府及其有关部门应当采取措施，推进废旧农膜和农药等农业投入品包装废弃物回收处理，推进农作物秸秆、畜禽粪污的资源化利用，严格控制河流湖库、近岸海域投饵网箱养殖。"⟩
     methods := [.literal]
     conclusion := "地方各级人民政府及其有关部门应当采取措施，推进废旧农膜和农药等农业投入品包装废弃物回收处理，推进农作物秸秆、畜禽粪污的资源化利用，严格控制河流湖库、近岸海域投饵网箱养殖。"
     scopeNote := "只核第40条第3款：第一项为地方各级人民政府及其有关部门与采取措施推进废旧农膜回收处理、采取措施推进农药等农业投入品包装废弃物回收处理、采取措施推进农作物秸秆资源化利用、采取措施推进畜禽粪污资源化利用、严格控制河流湖库投饵网箱养殖、严格控制近岸海域投饵网箱养殖的合取，第二项为地方各级人民政府及其有关部门与采取措施推进废旧农膜回收处理的合取，第三项为地方各级人民政府及其有关部门与6项任一的合取，第四项为地方各级人民政府及其有关部门与严格控制近岸海域投饵网箱养殖的合取；农药等农业投入品包装废弃物的列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为地方各级人民政府及其有关部门", "是否采取措施推进废旧农膜回收处理", "是否采取措施推进农药等农业投入品包装废弃物回收处理", "是否采取措施推进农作物秸秆资源化利用", "是否采取措施推进畜禽粪污资源化利用", "是否严格控制河流湖库投饵网箱养殖", "是否严格控制近岸海域投饵网箱养殖"] },
   fun subject recycleWasteAgriculturalFilm recyclePesticidePackagingWaste utiliseCropStraw utiliseLivestockManure controlRiverLakeReservoirCageAquaculture controlCoastalCageAquaculture => ⟨((((((subject.and recycleWasteAgriculturalFilm).and recyclePesticidePackagingWaste).and utiliseCropStraw).and utiliseLivestockManure).and controlRiverLakeReservoirCageAquaculture).and controlCoastalCageAquaculture), (subject.and recycleWasteAgriculturalFilm), (subject.and (((((recycleWasteAgriculturalFilm.or recyclePesticidePackagingWaste).or utiliseCropStraw).or utiliseLivestockManure).or controlRiverLakeReservoirCageAquaculture).or controlCoastalCageAquaculture)), (subject.and controlCoastalCageAquaculture)⟩⟩


theorem article40Paragraph3_established :
    article40Paragraph3.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article40Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article40Paragraph3.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article40Paragraph3_gates :
    (article40Paragraph3.expected .negated .established .established .established .established .established .established).first = .negated ∧ (article40Paragraph3.expected .negated .established .established .established .established .established .established).third = .negated ∧
    (article40Paragraph3.expected .undetermined .established .established .established .established .established .established).first = .undetermined ∧ (article40Paragraph3.expected .established .negated .established .established .established .established .established).first = .negated ∧
    (article40Paragraph3.expected .established .negated .established .established .established .established .established).third = .established ∧ (article40Paragraph3.expected .established .negated .established .established .established .established .established).second = .negated ∧
    (article40Paragraph3.expected .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article40Paragraph3.expected .established .undetermined .established .established .established .established .established).third = .established ∧
    (article40Paragraph3.expected .established .undetermined .established .established .established .established .established).second = .undetermined ∧ (article40Paragraph3.expected .established .established .negated .negated .negated .negated .negated).first = .negated ∧
    (article40Paragraph3.expected .established .established .negated .negated .negated .negated .negated).third = .established ∧ (article40Paragraph3.expected .established .established .negated .negated .negated .negated .negated).second = .established ∧
    (article40Paragraph3.expected .established .established .negated .established .established .established .established).first = .negated ∧ (article40Paragraph3.expected .established .established .negated .established .established .established .established).third = .established ∧
    (article40Paragraph3.expected .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article40Paragraph3.expected .established .established .undetermined .established .established .established .established).third = .established ∧
    (article40Paragraph3.expected .established .negated .established .negated .negated .negated .negated).first = .negated ∧ (article40Paragraph3.expected .established .negated .established .negated .negated .negated .negated).third = .established ∧
    (article40Paragraph3.expected .established .established .established .negated .established .established .established).first = .negated ∧ (article40Paragraph3.expected .established .established .established .negated .established .established .established).third = .established ∧
    (article40Paragraph3.expected .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article40Paragraph3.expected .established .established .established .undetermined .established .established .established).third = .established ∧
    (article40Paragraph3.expected .established .negated .negated .established .negated .negated .negated).first = .negated ∧ (article40Paragraph3.expected .established .negated .negated .established .negated .negated .negated).third = .established ∧
    (article40Paragraph3.expected .established .established .established .established .negated .established .established).first = .negated ∧ (article40Paragraph3.expected .established .established .established .established .negated .established .established).third = .established ∧
    (article40Paragraph3.expected .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article40Paragraph3.expected .established .established .established .established .undetermined .established .established).third = .established ∧
    (article40Paragraph3.expected .established .negated .negated .negated .established .negated .negated).first = .negated ∧ (article40Paragraph3.expected .established .negated .negated .negated .established .negated .negated).third = .established ∧
    (article40Paragraph3.expected .established .established .established .established .established .negated .established).first = .negated ∧ (article40Paragraph3.expected .established .established .established .established .established .negated .established).third = .established ∧
    (article40Paragraph3.expected .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article40Paragraph3.expected .established .established .established .established .established .undetermined .established).third = .established ∧
    (article40Paragraph3.expected .established .negated .negated .negated .negated .established .negated).first = .negated ∧ (article40Paragraph3.expected .established .negated .negated .negated .negated .established .negated).third = .established ∧
    (article40Paragraph3.expected .established .established .established .established .established .established .negated).first = .negated ∧ (article40Paragraph3.expected .established .established .established .established .established .established .negated).third = .established ∧
    (article40Paragraph3.expected .established .established .established .established .established .established .negated).fourth = .negated ∧ (article40Paragraph3.expected .established .established .established .established .established .established .undetermined).first = .undetermined ∧
    (article40Paragraph3.expected .established .established .established .established .established .established .undetermined).third = .established ∧ (article40Paragraph3.expected .established .established .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article40Paragraph3.expected .established .negated .negated .negated .negated .negated .established).first = .negated ∧ (article40Paragraph3.expected .established .negated .negated .negated .negated .negated .established).third = .established ∧
    (article40Paragraph3.expected .established .negated .negated .negated .negated .negated .established).fourth = .established ∧
    article40Paragraph3.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article40Paragraph3.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article40Paragraph3.expected .established .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article40Paragraph3.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article40Paragraph3.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article40Paragraph3.expected .established .established .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article40Paragraph3.expected .established .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article40Paragraph3_characterization (subject : FactStatus) (recycleWasteAgriculturalFilm : FactStatus) (recyclePesticidePackagingWaste : FactStatus) (utiliseCropStraw : FactStatus) (utiliseLivestockManure : FactStatus) (controlRiverLakeReservoirCageAquaculture : FactStatus) (controlCoastalCageAquaculture : FactStatus) :
    article40Paragraph3.expected subject recycleWasteAgriculturalFilm recyclePesticidePackagingWaste utiliseCropStraw utiliseLivestockManure controlRiverLakeReservoirCageAquaculture controlCoastalCageAquaculture = ⟨((((((subject.and recycleWasteAgriculturalFilm).and recyclePesticidePackagingWaste).and utiliseCropStraw).and utiliseLivestockManure).and controlRiverLakeReservoirCageAquaculture).and controlCoastalCageAquaculture), (subject.and recycleWasteAgriculturalFilm), (subject.and (((((recycleWasteAgriculturalFilm.or recyclePesticidePackagingWaste).or utiliseCropStraw).or utiliseLivestockManure).or controlRiverLakeReservoirCageAquaculture).or controlCoastalCageAquaculture)), (subject.and controlCoastalCageAquaculture)⟩ :=
  rfl


end CnLaw.Semantics.Economic.RuralRevitalization.Ecology

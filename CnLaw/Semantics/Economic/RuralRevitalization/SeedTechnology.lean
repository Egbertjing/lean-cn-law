import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第15、16、17、18条 · 种业、农业科技创新推广与机械化信息化

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰；开放
PR中第1、2、3、5、6、7、8、9条专题（#2985）与
第10、11、12、13条专题（#2987）不重叠，Issue与
Discussion中无乡村振兴促进法专题。本专题接续
第15、16、17、18条。第74条施行条款按仓库统一
效力事件机制处理，本专题不另写本地日期比较，
待共享效力事件登记覆盖 cn_05_060 后绑定，故不
在本专题范围内。第19条第1款与第21条第2款在
固定镜像中截断，本专题不建模、不补造。

本专题只核上述四条：第15条种质资源、育种与
种业安全审查；第16条农业科技创新与科研制度
投入；第17条农业技术推广体系与激励分享机制；
第18条农业机械化与信息化。每项以主体类别为
独立入参门控，并列行为逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取
即确立，未定只在可能影响结果时传播、不塌陷
为否定、也不污染无关结论。等字列举不穷尽。
结论字段依次为第一至第四项职责或者触发状态；
否定只表示本条该项未触发，不表示其他条文无
相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.SeedTechnology
open CnLaw CnLaw.Organization

/-- 种业、农业科技创新推广与机械化信息化结论：第一至第四项职责或者触发状态。 -/
@[legal_model] structure RuralRevitalizationSeedTechnologyOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article15Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationSeedTechnologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 15, "1"⟩, "国家加强农业种质资源保护利用和种质资源库建设，支持育种基础性、前沿性和应用技术研究，实施农作物和畜禽等良种培育、育种关键技术攻关，鼓励种业科技成果转化和优良品种推广，建立并实施种业国家安全审查机制，促进种业高质量发展。"⟩
     methods := [.literal]
     conclusion := "国家加强农业种质资源保护利用和种质资源库建设，支持育种基础性、前沿性和应用技术研究，实施农作物和畜禽等良种培育、育种关键技术攻关，鼓励种业科技成果转化和优良品种推广，建立并实施种业国家安全审查机制，促进种业高质量发展。"
     scopeNote := "只核第15条：第一项为国家与加强农业种质资源保护利用和种质资源库建设、支持育种基础性前沿性和应用技术研究、实施农作物和畜禽等良种培育和育种关键技术攻关、鼓励种业科技成果转化和优良品种推广、建立并实施种业国家安全审查机制、促进种业高质量发展的合取，第二项为国家与加强农业种质资源保护利用和种质资源库建设的合取，第三项为国家与六项任一的合取，第四项为国家与促进种业高质量发展的合取；等列举不穷尽，主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否加强农业种质资源保护利用和种质资源库建设", "是否支持育种基础性、前沿性和应用技术研究", "是否实施农作物和畜禽等良种培育、育种关键技术攻关", "是否鼓励种业科技成果转化和优良品种推广", "是否建立并实施种业国家安全审查机制", "是否促进种业高质量发展"] },
   fun state germplasmProtection supportBreedingResearch implementBreeding encourageTransformation seedSecurityReview promoteSeedIndustry => ⟨((((((state.and germplasmProtection).and supportBreedingResearch).and implementBreeding).and encourageTransformation).and seedSecurityReview).and promoteSeedIndustry), (state.and germplasmProtection), (state.and (((((germplasmProtection.or supportBreedingResearch).or implementBreeding).or encourageTransformation).or seedSecurityReview).or promoteSeedIndustry)), (state.and promoteSeedIndustry)⟩⟩

theorem article15Paragraph1_established :
    article15Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article15Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article15Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article15Paragraph1_gates :
    (article15Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article15Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧
    (article15Paragraph1.expected .established .established .established .established .established .established .established).first = .established ∧
    article15Paragraph1.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article15Paragraph1.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article15Paragraph1.expected .established .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article15Paragraph1.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article15Paragraph1.expected .established .negated .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article15Paragraph1.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article15Paragraph1.expected .established .established .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article15Paragraph1.expected .established .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article15Paragraph1_characterization (state : FactStatus) (germplasmProtection : FactStatus) (supportBreedingResearch : FactStatus) (implementBreeding : FactStatus) (encourageTransformation : FactStatus) (seedSecurityReview : FactStatus) (promoteSeedIndustry : FactStatus) :
    article15Paragraph1.expected state germplasmProtection supportBreedingResearch implementBreeding encourageTransformation seedSecurityReview promoteSeedIndustry = ⟨((((((state.and germplasmProtection).and supportBreedingResearch).and implementBreeding).and encourageTransformation).and seedSecurityReview).and promoteSeedIndustry), (state.and germplasmProtection), (state.and (((((germplasmProtection.or supportBreedingResearch).or implementBreeding).or encourageTransformation).or seedSecurityReview).or promoteSeedIndustry)), (state.and promoteSeedIndustry)⟩ :=
  rfl


@[legal_model] def article16Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationSeedTechnologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 16, "1"⟩, "国家采取措施加强农业科技创新，培育创新主体，构建以企业为主体、产学研协同的创新机制，强化高等学校、科研机构、农业企业创新能力，建立创新平台，加强新品种、新技术、新装备、新产品研发，加强农业知识产权保护，推进生物种业、智慧农业、设施农业、农产品加工、绿色农业投入品等领域创新，建设现代农业产业技术体系，推动农业农村创新驱动发展。"⟩
     methods := [.literal]
     conclusion := "国家采取措施加强农业科技创新，培育创新主体，构建以企业为主体、产学研协同的创新机制，强化高等学校、科研机构、农业企业创新能力，建立创新平台，加强新品种、新技术、新装备、新产品研发，加强农业知识产权保护，推进生物种业、智慧农业、设施农业、农产品加工、绿色农业投入品等领域创新，建设现代农业产业技术体系，推动农业农村创新驱动发展。"
     scopeNote := "只核第16条第1款：第一项为国家与采取措施加强农业科技创新、培育创新主体、构建以企业为主体产学研协同的创新机制、强化高等学校科研机构农业企业创新能力、建立创新平台、加强新品种新技术新装备新产品研发、加强农业知识产权保护、推进生物种业智慧农业设施农业农产品加工绿色农业投入品等领域创新、建设现代农业产业技术体系、推动农业农村创新驱动发展的合取，第二项为国家与采取措施加强农业科技创新的合取，第三项为国家与十项任一的合取，第四项为国家与推动农业农村创新驱动发展的合取；等领域列举不穷尽，主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否采取措施加强农业科技创新", "是否培育创新主体", "是否构建以企业为主体、产学研协同的创新机制", "是否强化高等学校、科研机构、农业企业创新能力", "是否建立创新平台", "是否加强新品种、新技术、新装备、新产品研发", "是否加强农业知识产权保护", "是否推进生物种业、智慧农业、设施农业、农产品加工、绿色农业投入品等领域创新", "是否建设现代农业产业技术体系", "是否推动农业农村创新驱动发展"] },
   fun state strengthenInnovation cultivateInnovationSubjects buildInnovationMechanism strengthenInnovationCapacity buildInnovationPlatforms strengthenResearchDevelopment intellectualPropertyProtection promoteFieldInnovation buildIndustryTechnologySystem promoteInnovationDrivenDevelopment => ⟨((((((((((state.and strengthenInnovation).and cultivateInnovationSubjects).and buildInnovationMechanism).and strengthenInnovationCapacity).and buildInnovationPlatforms).and strengthenResearchDevelopment).and intellectualPropertyProtection).and promoteFieldInnovation).and buildIndustryTechnologySystem).and promoteInnovationDrivenDevelopment), (state.and strengthenInnovation), (state.and (((((((((strengthenInnovation.or cultivateInnovationSubjects).or buildInnovationMechanism).or strengthenInnovationCapacity).or buildInnovationPlatforms).or strengthenResearchDevelopment).or intellectualPropertyProtection).or promoteFieldInnovation).or buildIndustryTechnologySystem).or promoteInnovationDrivenDevelopment)), (state.and promoteInnovationDrivenDevelopment)⟩⟩

theorem article16Paragraph1_established :
    article16Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article16Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article16Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article16Paragraph1_gates :
    (article16Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article16Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧
    (article16Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established).first = .established ∧
    article16Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article16Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article16Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article16Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article16Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article16Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article16Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article16Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article16Paragraph1_characterization (state : FactStatus) (strengthenInnovation : FactStatus) (cultivateInnovationSubjects : FactStatus) (buildInnovationMechanism : FactStatus) (strengthenInnovationCapacity : FactStatus) (buildInnovationPlatforms : FactStatus) (strengthenResearchDevelopment : FactStatus) (intellectualPropertyProtection : FactStatus) (promoteFieldInnovation : FactStatus) (buildIndustryTechnologySystem : FactStatus) (promoteInnovationDrivenDevelopment : FactStatus) :
    article16Paragraph1.expected state strengthenInnovation cultivateInnovationSubjects buildInnovationMechanism strengthenInnovationCapacity buildInnovationPlatforms strengthenResearchDevelopment intellectualPropertyProtection promoteFieldInnovation buildIndustryTechnologySystem promoteInnovationDrivenDevelopment = ⟨((((((((((state.and strengthenInnovation).and cultivateInnovationSubjects).and buildInnovationMechanism).and strengthenInnovationCapacity).and buildInnovationPlatforms).and strengthenResearchDevelopment).and intellectualPropertyProtection).and promoteFieldInnovation).and buildIndustryTechnologySystem).and promoteInnovationDrivenDevelopment), (state.and strengthenInnovation), (state.and (((((((((strengthenInnovation.or cultivateInnovationSubjects).or buildInnovationMechanism).or strengthenInnovationCapacity).or buildInnovationPlatforms).or strengthenResearchDevelopment).or intellectualPropertyProtection).or promoteFieldInnovation).or buildIndustryTechnologySystem).or promoteInnovationDrivenDevelopment)), (state.and promoteInnovationDrivenDevelopment)⟩ :=
  rfl


@[legal_model] def article16Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationSeedTechnologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 16, "2"⟩, "国家健全农业科研项目评审、人才评价、成果产权保护制度，保障对农业科技基础性、公益性研究的投入，激发农业科技人员创新积极性。"⟩
     methods := [.literal]
     conclusion := "国家健全农业科研项目评审、人才评价、成果产权保护制度，保障对农业科技基础性、公益性研究的投入，激发农业科技人员创新积极性。"
     scopeNote := "只核第16条第2款：第一项为国家与健全农业科研项目评审人才评价成果产权保护制度、保障对农业科技基础性公益性研究的投入、激发农业科技人员创新积极性的合取，第二项为国家与健全相关制度的合取，第三项为国家与三项任一的合取，第四项为国家与激发农业科技人员创新积极性的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否健全农业科研项目评审、人才评价、成果产权保护制度", "是否保障对农业科技基础性、公益性研究的投入", "是否激发农业科技人员创新积极性"] },
   fun state improveResearchSystems guaranteeResearchInvestment stimulateInnovationEnthusiasm => ⟨(((state.and improveResearchSystems).and guaranteeResearchInvestment).and stimulateInnovationEnthusiasm), (state.and improveResearchSystems), (state.and ((improveResearchSystems.or guaranteeResearchInvestment).or stimulateInnovationEnthusiasm)), (state.and stimulateInnovationEnthusiasm)⟩⟩

theorem article16Paragraph2_established :
    article16Paragraph2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article16Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article16Paragraph2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article16Paragraph2_gates :
    (article16Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article16Paragraph2.expected .negated .negated .negated .negated).first = .negated ∧
    (article16Paragraph2.expected .established .established .established .established).first = .established ∧
    article16Paragraph2.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article16Paragraph2.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article16Paragraph2.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article16Paragraph2.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article16Paragraph2.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article16Paragraph2.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article16Paragraph2.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article16Paragraph2.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article16Paragraph2_characterization (state : FactStatus) (improveResearchSystems : FactStatus) (guaranteeResearchInvestment : FactStatus) (stimulateInnovationEnthusiasm : FactStatus) :
    article16Paragraph2.expected state improveResearchSystems guaranteeResearchInvestment stimulateInnovationEnthusiasm = ⟨(((state.and improveResearchSystems).and guaranteeResearchInvestment).and stimulateInnovationEnthusiasm), (state.and improveResearchSystems), (state.and ((improveResearchSystems.or guaranteeResearchInvestment).or stimulateInnovationEnthusiasm)), (state.and stimulateInnovationEnthusiasm)⟩ :=
  rfl


@[legal_model] def article17Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationSeedTechnologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 17, "1"⟩, "国家加强农业技术推广体系建设，促进建立有利于农业科技成果转化推广的激励机制和利益分享机制，鼓励企业、高等学校、职业学校、科研机构、科学技术社会团体、农民专业合作社、农业专业化社会化服务组织、农业科技人员等创新推广方式，开展农业技术推广服务。"⟩
     methods := [.literal]
     conclusion := "国家加强农业技术推广体系建设，促进建立有利于农业科技成果转化推广的激励机制和利益分享机制，鼓励企业、高等学校、职业学校、科研机构、科学技术社会团体、农民专业合作社、农业专业化社会化服务组织、农业科技人员等创新推广方式，开展农业技术推广服务。"
     scopeNote := "只核第17条：第一项为国家与加强农业技术推广体系建设、促进建立有利于农业科技成果转化推广的激励机制和利益分享机制、鼓励企业高等学校职业学校科研机构科学技术社会团体农民专业合作社农业专业化社会化服务组织农业科技人员等创新推广方式开展农业技术推广服务的合取，第二项为国家与加强农业技术推广体系建设的合取，第三项为国家与三项任一的合取，第四项为国家与鼓励相关主体创新推广方式开展农业技术推广服务的合取；等主体列举不穷尽，主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否加强农业技术推广体系建设", "是否促进建立有利于农业科技成果转化推广的激励机制和利益分享机制", "是否鼓励企业、高等学校、职业学校、科研机构、科学技术社会团体、农民专业合作社、农业专业化社会化服务组织、农业科技人员等创新推广方式，开展农业技术推广服务"] },
   fun state strengthenExtensionSystem promoteIncentiveMechanisms encourageInnovativeExtension => ⟨(((state.and strengthenExtensionSystem).and promoteIncentiveMechanisms).and encourageInnovativeExtension), (state.and strengthenExtensionSystem), (state.and ((strengthenExtensionSystem.or promoteIncentiveMechanisms).or encourageInnovativeExtension)), (state.and encourageInnovativeExtension)⟩⟩

theorem article17Paragraph1_established :
    article17Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article17Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article17Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article17Paragraph1_gates :
    (article17Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article17Paragraph1.expected .negated .negated .negated .negated).first = .negated ∧
    (article17Paragraph1.expected .established .established .established .established).first = .established ∧
    article17Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article17Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article17Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article17Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article17Paragraph1.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article17Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article17Paragraph1.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article17Paragraph1.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article17Paragraph1_characterization (state : FactStatus) (strengthenExtensionSystem : FactStatus) (promoteIncentiveMechanisms : FactStatus) (encourageInnovativeExtension : FactStatus) :
    article17Paragraph1.expected state strengthenExtensionSystem promoteIncentiveMechanisms encourageInnovativeExtension = ⟨(((state.and strengthenExtensionSystem).and promoteIncentiveMechanisms).and encourageInnovativeExtension), (state.and strengthenExtensionSystem), (state.and ((strengthenExtensionSystem.or promoteIncentiveMechanisms).or encourageInnovativeExtension)), (state.and encourageInnovativeExtension)⟩ :=
  rfl


@[legal_model] def article18Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationSeedTechnologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 18, "1"⟩, "国家鼓励农业机械生产研发和推广应用，推进主要农作物生产全程机械化，提高设施农业、林草业、畜牧业、渔业和农产品初加工的装备水平，推动农机农艺融合、机械化信息化融合，促进机械化生产与农田建设相适应、服务模式与农业适度规模经营相适应。"⟩
     methods := [.literal]
     conclusion := "国家鼓励农业机械生产研发和推广应用，推进主要农作物生产全程机械化，提高设施农业、林草业、畜牧业、渔业和农产品初加工的装备水平，推动农机农艺融合、机械化信息化融合，促进机械化生产与农田建设相适应、服务模式与农业适度规模经营相适应。"
     scopeNote := "只核第18条第1款：第一项为国家与鼓励农业机械生产研发和推广应用、推进主要农作物生产全程机械化、提高设施农业林草业畜牧业渔业和农产品初加工的装备水平、推动农机农艺融合和机械化信息化融合、促进机械化生产与农田建设相适应和服务模式与农业适度规模经营相适应的合取，第二项为国家与鼓励农业机械生产研发和推广应用的合取，第三项为国家与五项任一的合取，第四项为国家与促进两项相适应的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否鼓励农业机械生产研发和推广应用", "是否推进主要农作物生产全程机械化", "是否提高设施农业、林草业、畜牧业、渔业和农产品初加工的装备水平", "是否推动农机农艺融合、机械化信息化融合", "是否促进机械化生产与农田建设相适应、服务模式与农业适度规模经营相适应"] },
   fun state encourageMachinery promoteMechanization improveEquipmentLevel promoteIntegration promoteAdaptation => ⟨(((((state.and encourageMachinery).and promoteMechanization).and improveEquipmentLevel).and promoteIntegration).and promoteAdaptation), (state.and encourageMachinery), (state.and ((((encourageMachinery.or promoteMechanization).or improveEquipmentLevel).or promoteIntegration).or promoteAdaptation)), (state.and promoteAdaptation)⟩⟩

theorem article18Paragraph1_established :
    article18Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article18Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article18Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article18Paragraph1_gates :
    (article18Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article18Paragraph1.expected .negated .negated .negated .negated .negated .negated).first = .negated ∧
    (article18Paragraph1.expected .established .established .established .established .established .established).first = .established ∧
    article18Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article18Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article18Paragraph1.expected .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article18Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article18Paragraph1.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article18Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article18Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article18Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article18Paragraph1_characterization (state : FactStatus) (encourageMachinery : FactStatus) (promoteMechanization : FactStatus) (improveEquipmentLevel : FactStatus) (promoteIntegration : FactStatus) (promoteAdaptation : FactStatus) :
    article18Paragraph1.expected state encourageMachinery promoteMechanization improveEquipmentLevel promoteIntegration promoteAdaptation = ⟨(((((state.and encourageMachinery).and promoteMechanization).and improveEquipmentLevel).and promoteIntegration).and promoteAdaptation), (state.and encourageMachinery), (state.and ((((encourageMachinery.or promoteMechanization).or improveEquipmentLevel).or promoteIntegration).or promoteAdaptation)), (state.and promoteAdaptation)⟩ :=
  rfl


@[legal_model] def article18Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationSeedTechnologyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 18, "2"⟩, "国家鼓励农业信息化建设，加强农业信息监测预警和综合服务，推进农业生产经营信息化。"⟩
     methods := [.literal]
     conclusion := "国家鼓励农业信息化建设，加强农业信息监测预警和综合服务，推进农业生产经营信息化。"
     scopeNote := "只核第18条第2款：第一项为国家与鼓励农业信息化建设、加强农业信息监测预警和综合服务、推进农业生产经营信息化的合取，第二项为国家与鼓励农业信息化建设的合取，第三项为国家与三项任一的合取，第四项为国家与推进农业生产经营信息化的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否鼓励农业信息化建设", "是否加强农业信息监测预警和综合服务", "是否推进农业生产经营信息化"] },
   fun state encourageInformatization strengthenInformationServices promoteProductionInformatization => ⟨(((state.and encourageInformatization).and strengthenInformationServices).and promoteProductionInformatization), (state.and encourageInformatization), (state.and ((encourageInformatization.or strengthenInformationServices).or promoteProductionInformatization)), (state.and promoteProductionInformatization)⟩⟩

theorem article18Paragraph2_established :
    article18Paragraph2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article18Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article18Paragraph2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article18Paragraph2_gates :
    (article18Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article18Paragraph2.expected .negated .negated .negated .negated).first = .negated ∧
    (article18Paragraph2.expected .established .established .established .established).first = .established ∧
    article18Paragraph2.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article18Paragraph2.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article18Paragraph2.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article18Paragraph2.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article18Paragraph2.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article18Paragraph2.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article18Paragraph2.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article18Paragraph2.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article18Paragraph2_characterization (state : FactStatus) (encourageInformatization : FactStatus) (strengthenInformationServices : FactStatus) (promoteProductionInformatization : FactStatus) :
    article18Paragraph2.expected state encourageInformatization strengthenInformationServices promoteProductionInformatization = ⟨(((state.and encourageInformatization).and strengthenInformationServices).and promoteProductionInformatization), (state.and encourageInformatization), (state.and ((encourageInformatization.or strengthenInformationServices).or promoteProductionInformatization)), (state.and promoteProductionInformatization)⟩ :=
  rfl


end CnLaw.Semantics.Economic.RuralRevitalization.SeedTechnology

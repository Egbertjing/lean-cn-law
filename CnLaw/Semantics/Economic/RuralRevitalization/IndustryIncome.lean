import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第19条第2款、第20条、第21条第1、3款、第22、23条 · 乡村产业发展、创业创新与农民增收、国有农场与供销合作社

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰；开放
PR中第1、2、3、5、6、7、8、9条专题、第10、11、
12、13条专题与第15、16、17、18条专题不重叠，
Issue中无乡村振兴促进法专题。本专题接续第19条
第2款、第20条、第21条第1、3款、第22、23条。
第19条第1款与第21条第2款在固定镜像中截断，
本专题不建模、不补造，并在此披露；故第19、21条
只核所列款项，不宣称整条已核。第74条施行条款
按仓库统一效力事件机制处理，本专题不另写本地
日期比较，待共享效力事件登记覆盖 cn_05_060 后
绑定，故不在本专题范围内。

本专题只核上述六款：第19条第2款发展乡村产业
合规要求；第20条创业创新扶持；第21条第1款
农民增收机制、第3款利益联结机制；第22条国有
农（林、牧、渔）场；第23条供销合作社改革。
每项以主体类别为独立入参门控，并列行为逐项
独立入参；合取与析取为强克莱尼语义，任一析取
分支确立时析取即确立，未定只在可能影响结果
时传播、不塌陷为否定、也不污染无关结论。等字
列举不穷尽。结论字段依次为第一至第四项职责
或者触发状态；否定只表示本款该项未触发，不
表示其他条文无相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.IndustryIncome
open CnLaw CnLaw.Organization

/-- 乡村产业发展、创业创新与农民增收、国有农场与供销合作社结论：第一至第四项职责或者触发状态。 -/
@[legal_model] structure RuralRevitalizationIndustryIncomeOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article19Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationIndustryIncomeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 19, "2"⟩, "发展乡村产业应当符合国土空间规划和产业政策、环境保护的要求。"⟩
     methods := [.literal]
     conclusion := "发展乡村产业应当符合国土空间规划和产业政策、环境保护的要求。"
     scopeNote := "只核第19条第2款：第一项为发展乡村产业的主体与符合国土空间规划、符合产业政策、符合环境保护的要求的合取，第二项为发展乡村产业的主体与符合国土空间规划的合取，第三项为发展乡村产业的主体与3项任一的合取，第四项为发展乡村产业的主体与符合环境保护的要求的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为发展乡村产业的主体", "是否符合国土空间规划", "是否符合产业政策", "是否符合环境保护的要求"] },
   fun subject complySpatialPlanning complyIndustrialPolicy complyEnvironmentalProtection => ⟨(((subject.and complySpatialPlanning).and complyIndustrialPolicy).and complyEnvironmentalProtection), (subject.and complySpatialPlanning), (subject.and ((complySpatialPlanning.or complyIndustrialPolicy).or complyEnvironmentalProtection)), (subject.and complyEnvironmentalProtection)⟩⟩

theorem article19Paragraph2_established :
    article19Paragraph2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article19Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article19Paragraph2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article19Paragraph2_gates :
    (article19Paragraph2.expected .negated .established .established .established).first = .negated ∧ (article19Paragraph2.expected .negated .established .established .established).third = .negated ∧
    (article19Paragraph2.expected .undetermined .established .established .established).first = .undetermined ∧
    (article19Paragraph2.expected .established .negated .established .established).first = .negated ∧ (article19Paragraph2.expected .established .negated .established .established).third = .established ∧
    (article19Paragraph2.expected .established .undetermined .established .established).first = .undetermined ∧ (article19Paragraph2.expected .established .undetermined .established .established).third = .established ∧
    (article19Paragraph2.expected .established .established .negated .negated).first = .negated ∧ (article19Paragraph2.expected .established .established .negated .negated).third = .established ∧
    (article19Paragraph2.expected .established .established .negated .established).first = .negated ∧ (article19Paragraph2.expected .established .established .negated .established).third = .established ∧
    (article19Paragraph2.expected .established .established .undetermined .established).first = .undetermined ∧ (article19Paragraph2.expected .established .established .undetermined .established).third = .established ∧
    (article19Paragraph2.expected .established .negated .established .negated).first = .negated ∧ (article19Paragraph2.expected .established .negated .established .negated).third = .established ∧
    (article19Paragraph2.expected .established .established .established .negated).first = .negated ∧ (article19Paragraph2.expected .established .established .established .negated).third = .established ∧
    (article19Paragraph2.expected .established .established .established .undetermined).first = .undetermined ∧ (article19Paragraph2.expected .established .established .established .undetermined).third = .established ∧
    (article19Paragraph2.expected .established .negated .negated .established).first = .negated ∧ (article19Paragraph2.expected .established .negated .negated .established).third = .established ∧
    article19Paragraph2.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article19Paragraph2.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article19Paragraph2.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article19Paragraph2.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article19Paragraph2.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article19Paragraph2.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article19Paragraph2.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article19Paragraph2.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article19Paragraph2_characterization (subject : FactStatus) (complySpatialPlanning : FactStatus) (complyIndustrialPolicy : FactStatus) (complyEnvironmentalProtection : FactStatus) :
    article19Paragraph2.expected subject complySpatialPlanning complyIndustrialPolicy complyEnvironmentalProtection = ⟨(((subject.and complySpatialPlanning).and complyIndustrialPolicy).and complyEnvironmentalProtection), (subject.and complySpatialPlanning), (subject.and ((complySpatialPlanning.or complyIndustrialPolicy).or complyEnvironmentalProtection)), (subject.and complyEnvironmentalProtection)⟩ :=
  rfl


@[legal_model] def article20Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationIndustryIncomeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 20, "1"⟩, "各级人民政府应当完善扶持政策，加强指导服务，支持农民、返乡入乡人员在乡村创业创新，促进乡村产业发展和农民就业。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当完善扶持政策，加强指导服务，支持农民、返乡入乡人员在乡村创业创新，促进乡村产业发展和农民就业。"
     scopeNote := "只核第20条第1款：第一项为各级人民政府与完善扶持政策、加强指导服务、支持农民、返乡入乡人员在乡村创业创新、促进乡村产业发展和农民就业的合取，第二项为各级人民政府与完善扶持政策的合取，第三项为各级人民政府与4项任一的合取，第四项为各级人民政府与促进乡村产业发展和农民就业的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否完善扶持政策", "是否加强指导服务", "是否支持农民、返乡入乡人员在乡村创业创新", "是否促进乡村产业发展和农民就业"] },
   fun subject improveSupportPolicies strengthenGuidanceServices supportRuralEntrepreneurship promoteIndustryAndEmployment => ⟨((((subject.and improveSupportPolicies).and strengthenGuidanceServices).and supportRuralEntrepreneurship).and promoteIndustryAndEmployment), (subject.and improveSupportPolicies), (subject.and (((improveSupportPolicies.or strengthenGuidanceServices).or supportRuralEntrepreneurship).or promoteIndustryAndEmployment)), (subject.and promoteIndustryAndEmployment)⟩⟩

theorem article20Paragraph1_established :
    article20Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article20Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article20Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article20Paragraph1_gates :
    (article20Paragraph1.expected .negated .established .established .established .established).first = .negated ∧ (article20Paragraph1.expected .negated .established .established .established .established).third = .negated ∧
    (article20Paragraph1.expected .undetermined .established .established .established .established).first = .undetermined ∧
    (article20Paragraph1.expected .established .negated .established .established .established).first = .negated ∧ (article20Paragraph1.expected .established .negated .established .established .established).third = .established ∧
    (article20Paragraph1.expected .established .undetermined .established .established .established).first = .undetermined ∧ (article20Paragraph1.expected .established .undetermined .established .established .established).third = .established ∧
    (article20Paragraph1.expected .established .established .negated .negated .negated).first = .negated ∧ (article20Paragraph1.expected .established .established .negated .negated .negated).third = .established ∧
    (article20Paragraph1.expected .established .established .negated .established .established).first = .negated ∧ (article20Paragraph1.expected .established .established .negated .established .established).third = .established ∧
    (article20Paragraph1.expected .established .established .undetermined .established .established).first = .undetermined ∧ (article20Paragraph1.expected .established .established .undetermined .established .established).third = .established ∧
    (article20Paragraph1.expected .established .negated .established .negated .negated).first = .negated ∧ (article20Paragraph1.expected .established .negated .established .negated .negated).third = .established ∧
    (article20Paragraph1.expected .established .established .established .negated .established).first = .negated ∧ (article20Paragraph1.expected .established .established .established .negated .established).third = .established ∧
    (article20Paragraph1.expected .established .established .established .undetermined .established).first = .undetermined ∧ (article20Paragraph1.expected .established .established .established .undetermined .established).third = .established ∧
    (article20Paragraph1.expected .established .negated .negated .established .negated).first = .negated ∧ (article20Paragraph1.expected .established .negated .negated .established .negated).third = .established ∧
    (article20Paragraph1.expected .established .established .established .established .negated).first = .negated ∧ (article20Paragraph1.expected .established .established .established .established .negated).third = .established ∧
    (article20Paragraph1.expected .established .established .established .established .undetermined).first = .undetermined ∧ (article20Paragraph1.expected .established .established .established .established .undetermined).third = .established ∧
    (article20Paragraph1.expected .established .negated .negated .negated .established).first = .negated ∧ (article20Paragraph1.expected .established .negated .negated .negated .established).third = .established ∧
    article20Paragraph1.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article20Paragraph1.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article20Paragraph1.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article20Paragraph1.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article20Paragraph1.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article20Paragraph1.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article20Paragraph1.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article20Paragraph1.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article20Paragraph1_characterization (subject : FactStatus) (improveSupportPolicies : FactStatus) (strengthenGuidanceServices : FactStatus) (supportRuralEntrepreneurship : FactStatus) (promoteIndustryAndEmployment : FactStatus) :
    article20Paragraph1.expected subject improveSupportPolicies strengthenGuidanceServices supportRuralEntrepreneurship promoteIndustryAndEmployment = ⟨((((subject.and improveSupportPolicies).and strengthenGuidanceServices).and supportRuralEntrepreneurship).and promoteIndustryAndEmployment), (subject.and improveSupportPolicies), (subject.and (((improveSupportPolicies.or strengthenGuidanceServices).or supportRuralEntrepreneurship).or promoteIndustryAndEmployment)), (subject.and promoteIndustryAndEmployment)⟩ :=
  rfl


@[legal_model] def article21Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationIndustryIncomeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 21, "1"⟩, "各级人民政府应当建立健全有利于农民收入稳定增长的机制，鼓励支持农民拓宽增收渠道，促进农民增加收入。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当建立健全有利于农民收入稳定增长的机制，鼓励支持农民拓宽增收渠道，促进农民增加收入。"
     scopeNote := "只核第21条第1款：第一项为各级人民政府与建立健全有利于农民收入稳定增长的机制、鼓励支持农民拓宽增收渠道、促进农民增加收入的合取，第二项为各级人民政府与建立健全有利于农民收入稳定增长的机制的合取，第三项为各级人民政府与3项任一的合取，第四项为各级人民政府与促进农民增加收入的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否建立健全有利于农民收入稳定增长的机制", "是否鼓励支持农民拓宽增收渠道", "是否促进农民增加收入"] },
   fun subject buildIncomeGrowthMechanism encourageIncomeChannels promoteFarmerIncomeIncrease => ⟨(((subject.and buildIncomeGrowthMechanism).and encourageIncomeChannels).and promoteFarmerIncomeIncrease), (subject.and buildIncomeGrowthMechanism), (subject.and ((buildIncomeGrowthMechanism.or encourageIncomeChannels).or promoteFarmerIncomeIncrease)), (subject.and promoteFarmerIncomeIncrease)⟩⟩

theorem article21Paragraph1_established :
    article21Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article21Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article21Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article21Paragraph1_gates :
    (article21Paragraph1.expected .negated .established .established .established).first = .negated ∧ (article21Paragraph1.expected .negated .established .established .established).third = .negated ∧
    (article21Paragraph1.expected .undetermined .established .established .established).first = .undetermined ∧
    (article21Paragraph1.expected .established .negated .established .established).first = .negated ∧ (article21Paragraph1.expected .established .negated .established .established).third = .established ∧
    (article21Paragraph1.expected .established .undetermined .established .established).first = .undetermined ∧ (article21Paragraph1.expected .established .undetermined .established .established).third = .established ∧
    (article21Paragraph1.expected .established .established .negated .negated).first = .negated ∧ (article21Paragraph1.expected .established .established .negated .negated).third = .established ∧
    (article21Paragraph1.expected .established .established .negated .established).first = .negated ∧ (article21Paragraph1.expected .established .established .negated .established).third = .established ∧
    (article21Paragraph1.expected .established .established .undetermined .established).first = .undetermined ∧ (article21Paragraph1.expected .established .established .undetermined .established).third = .established ∧
    (article21Paragraph1.expected .established .negated .established .negated).first = .negated ∧ (article21Paragraph1.expected .established .negated .established .negated).third = .established ∧
    (article21Paragraph1.expected .established .established .established .negated).first = .negated ∧ (article21Paragraph1.expected .established .established .established .negated).third = .established ∧
    (article21Paragraph1.expected .established .established .established .undetermined).first = .undetermined ∧ (article21Paragraph1.expected .established .established .established .undetermined).third = .established ∧
    (article21Paragraph1.expected .established .negated .negated .established).first = .negated ∧ (article21Paragraph1.expected .established .negated .negated .established).third = .established ∧
    article21Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article21Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article21Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article21Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article21Paragraph1.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article21Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article21Paragraph1.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article21Paragraph1.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article21Paragraph1_characterization (subject : FactStatus) (buildIncomeGrowthMechanism : FactStatus) (encourageIncomeChannels : FactStatus) (promoteFarmerIncomeIncrease : FactStatus) :
    article21Paragraph1.expected subject buildIncomeGrowthMechanism encourageIncomeChannels promoteFarmerIncomeIncrease = ⟨(((subject.and buildIncomeGrowthMechanism).and encourageIncomeChannels).and promoteFarmerIncomeIncrease), (subject.and buildIncomeGrowthMechanism), (subject.and ((buildIncomeGrowthMechanism.or encourageIncomeChannels).or promoteFarmerIncomeIncrease)), (subject.and promoteFarmerIncomeIncrease)⟩ :=
  rfl


@[legal_model] def article21Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationIndustryIncomeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 21, "3"⟩, "国家支持农民专业合作社、家庭农场和涉农企业、电子商务企业、农业专业化社会化服务组织等以多种方式与农民建立紧密型利益联结机制，让农民共享全产业链增值收益。"⟩
     methods := [.literal]
     conclusion := "国家支持农民专业合作社、家庭农场和涉农企业、电子商务企业、农业专业化社会化服务组织等以多种方式与农民建立紧密型利益联结机制，让农民共享全产业链增值收益。"
     scopeNote := "只核第21条第3款：第一项为国家与支持农民专业合作社、家庭农场和涉农企业、电子商务企业、农业专业化社会化服务组织等以多种方式与农民建立紧密型利益联结机制、让农民共享全产业链增值收益的合取，第二项为国家与支持农民专业合作社、家庭农场和涉农企业、电子商务企业、农业专业化社会化服务组织等以多种方式与农民建立紧密型利益联结机制的合取，第三项为国家与2项任一的合取，第四项为国家与让农民共享全产业链增值收益的合取；等主体列举不穷尽，主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否支持农民专业合作社、家庭农场和涉农企业、电子商务企业、农业专业化社会化服务组织等以多种方式与农民建立紧密型利益联结机制", "是否让农民共享全产业链增值收益"] },
   fun subject supportInterestLinkage shareValueAddedGains => ⟨((subject.and supportInterestLinkage).and shareValueAddedGains), (subject.and supportInterestLinkage), (subject.and (supportInterestLinkage.or shareValueAddedGains)), (subject.and shareValueAddedGains)⟩⟩

theorem article21Paragraph3_established :
    article21Paragraph3.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article21Paragraph3.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article21Paragraph3.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article21Paragraph3_gates :
    (article21Paragraph3.expected .negated .established .established).first = .negated ∧ (article21Paragraph3.expected .negated .established .established).third = .negated ∧
    (article21Paragraph3.expected .undetermined .established .established).first = .undetermined ∧
    (article21Paragraph3.expected .established .negated .established).first = .negated ∧ (article21Paragraph3.expected .established .negated .established).third = .established ∧
    (article21Paragraph3.expected .established .undetermined .established).first = .undetermined ∧ (article21Paragraph3.expected .established .undetermined .established).third = .established ∧
    (article21Paragraph3.expected .established .established .negated).first = .negated ∧ (article21Paragraph3.expected .established .established .negated).third = .established ∧
    (article21Paragraph3.expected .established .established .negated).first = .negated ∧ (article21Paragraph3.expected .established .established .negated).third = .established ∧
    (article21Paragraph3.expected .established .established .undetermined).first = .undetermined ∧ (article21Paragraph3.expected .established .established .undetermined).third = .established ∧
    (article21Paragraph3.expected .established .negated .established).first = .negated ∧ (article21Paragraph3.expected .established .negated .established).third = .established ∧
    article21Paragraph3.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article21Paragraph3.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article21Paragraph3.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article21Paragraph3.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article21Paragraph3.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ := by
  decide

theorem article21Paragraph3_characterization (subject : FactStatus) (supportInterestLinkage : FactStatus) (shareValueAddedGains : FactStatus) :
    article21Paragraph3.expected subject supportInterestLinkage shareValueAddedGains = ⟨((subject.and supportInterestLinkage).and shareValueAddedGains), (subject.and supportInterestLinkage), (subject.and (supportInterestLinkage.or shareValueAddedGains)), (subject.and shareValueAddedGains)⟩ :=
  rfl


@[legal_model] def article22Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationIndustryIncomeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 22, "1"⟩, "各级人民政府应当加强国有农（林、牧、渔）场规划建设，推进国有农（林、牧、渔）场现代农业发展，鼓励国有农（林、牧、渔）场在农业农村现代化建设中发挥示范引领作用。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当加强国有农（林、牧、渔）场规划建设，推进国有农（林、牧、渔）场现代农业发展，鼓励国有农（林、牧、渔）场在农业农村现代化建设中发挥示范引领作用。"
     scopeNote := "只核第22条第1款：第一项为各级人民政府与加强国有农（林、牧、渔）场规划建设、推进国有农（林、牧、渔）场现代农业发展、鼓励国有农（林、牧、渔）场在农业农村现代化建设中发挥示范引领作用的合取，第二项为各级人民政府与加强国有农（林、牧、渔）场规划建设的合取，第三项为各级人民政府与3项任一的合取，第四项为各级人民政府与鼓励国有农（林、牧、渔）场在农业农村现代化建设中发挥示范引领作用的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否加强国有农（林、牧、渔）场规划建设", "是否推进国有农（林、牧、渔）场现代农业发展", "是否鼓励国有农（林、牧、渔）场在农业农村现代化建设中发挥示范引领作用"] },
   fun subject strengthenStateFarmPlanning promoteStateFarmModernAgriculture encourageStateFarmDemonstration => ⟨(((subject.and strengthenStateFarmPlanning).and promoteStateFarmModernAgriculture).and encourageStateFarmDemonstration), (subject.and strengthenStateFarmPlanning), (subject.and ((strengthenStateFarmPlanning.or promoteStateFarmModernAgriculture).or encourageStateFarmDemonstration)), (subject.and encourageStateFarmDemonstration)⟩⟩

theorem article22Paragraph1_established :
    article22Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article22Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article22Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article22Paragraph1_gates :
    (article22Paragraph1.expected .negated .established .established .established).first = .negated ∧ (article22Paragraph1.expected .negated .established .established .established).third = .negated ∧
    (article22Paragraph1.expected .undetermined .established .established .established).first = .undetermined ∧
    (article22Paragraph1.expected .established .negated .established .established).first = .negated ∧ (article22Paragraph1.expected .established .negated .established .established).third = .established ∧
    (article22Paragraph1.expected .established .undetermined .established .established).first = .undetermined ∧ (article22Paragraph1.expected .established .undetermined .established .established).third = .established ∧
    (article22Paragraph1.expected .established .established .negated .negated).first = .negated ∧ (article22Paragraph1.expected .established .established .negated .negated).third = .established ∧
    (article22Paragraph1.expected .established .established .negated .established).first = .negated ∧ (article22Paragraph1.expected .established .established .negated .established).third = .established ∧
    (article22Paragraph1.expected .established .established .undetermined .established).first = .undetermined ∧ (article22Paragraph1.expected .established .established .undetermined .established).third = .established ∧
    (article22Paragraph1.expected .established .negated .established .negated).first = .negated ∧ (article22Paragraph1.expected .established .negated .established .negated).third = .established ∧
    (article22Paragraph1.expected .established .established .established .negated).first = .negated ∧ (article22Paragraph1.expected .established .established .established .negated).third = .established ∧
    (article22Paragraph1.expected .established .established .established .undetermined).first = .undetermined ∧ (article22Paragraph1.expected .established .established .established .undetermined).third = .established ∧
    (article22Paragraph1.expected .established .negated .negated .established).first = .negated ∧ (article22Paragraph1.expected .established .negated .negated .established).third = .established ∧
    article22Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article22Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article22Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article22Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article22Paragraph1.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article22Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article22Paragraph1.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article22Paragraph1.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article22Paragraph1_characterization (subject : FactStatus) (strengthenStateFarmPlanning : FactStatus) (promoteStateFarmModernAgriculture : FactStatus) (encourageStateFarmDemonstration : FactStatus) :
    article22Paragraph1.expected subject strengthenStateFarmPlanning promoteStateFarmModernAgriculture encourageStateFarmDemonstration = ⟨(((subject.and strengthenStateFarmPlanning).and promoteStateFarmModernAgriculture).and encourageStateFarmDemonstration), (subject.and strengthenStateFarmPlanning), (subject.and ((strengthenStateFarmPlanning.or promoteStateFarmModernAgriculture).or encourageStateFarmDemonstration)), (subject.and encourageStateFarmDemonstration)⟩ :=
  rfl


@[legal_model] def article23Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationIndustryIncomeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 23, "1"⟩, "各级人民政府应当深化供销合作社综合改革，鼓励供销合作社加强与农民利益联结，完善市场运作机制，强化为农服务功能，发挥其为农服务综合性合作经济组织的作用。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当深化供销合作社综合改革，鼓励供销合作社加强与农民利益联结，完善市场运作机制，强化为农服务功能，发挥其为农服务综合性合作经济组织的作用。"
     scopeNote := "只核第23条第1款：第一项为各级人民政府与深化供销合作社综合改革、鼓励供销合作社加强与农民利益联结、完善市场运作机制、强化为农服务功能、发挥其为农服务综合性合作经济组织的作用的合取，第二项为各级人民政府与深化供销合作社综合改革的合取，第三项为各级人民政府与5项任一的合取，第四项为各级人民政府与发挥其为农服务综合性合作经济组织的作用的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否深化供销合作社综合改革", "是否鼓励供销合作社加强与农民利益联结", "是否完善市场运作机制", "是否强化为农服务功能", "是否发挥其为农服务综合性合作经济组织的作用"] },
   fun subject deepenSupplyMarketingReform encourageCooperativeFarmerLinkage improveMarketOperationMechanism strengthenFarmerServiceFunction exertCooperativeRole => ⟨(((((subject.and deepenSupplyMarketingReform).and encourageCooperativeFarmerLinkage).and improveMarketOperationMechanism).and strengthenFarmerServiceFunction).and exertCooperativeRole), (subject.and deepenSupplyMarketingReform), (subject.and ((((deepenSupplyMarketingReform.or encourageCooperativeFarmerLinkage).or improveMarketOperationMechanism).or strengthenFarmerServiceFunction).or exertCooperativeRole)), (subject.and exertCooperativeRole)⟩⟩

theorem article23Paragraph1_established :
    article23Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article23Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article23Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article23Paragraph1_gates :
    (article23Paragraph1.expected .negated .established .established .established .established .established).first = .negated ∧ (article23Paragraph1.expected .negated .established .established .established .established .established).third = .negated ∧
    (article23Paragraph1.expected .undetermined .established .established .established .established .established).first = .undetermined ∧
    (article23Paragraph1.expected .established .negated .established .established .established .established).first = .negated ∧ (article23Paragraph1.expected .established .negated .established .established .established .established).third = .established ∧
    (article23Paragraph1.expected .established .undetermined .established .established .established .established).first = .undetermined ∧ (article23Paragraph1.expected .established .undetermined .established .established .established .established).third = .established ∧
    (article23Paragraph1.expected .established .established .negated .negated .negated .negated).first = .negated ∧ (article23Paragraph1.expected .established .established .negated .negated .negated .negated).third = .established ∧
    (article23Paragraph1.expected .established .established .negated .established .established .established).first = .negated ∧ (article23Paragraph1.expected .established .established .negated .established .established .established).third = .established ∧
    (article23Paragraph1.expected .established .established .undetermined .established .established .established).first = .undetermined ∧ (article23Paragraph1.expected .established .established .undetermined .established .established .established).third = .established ∧
    (article23Paragraph1.expected .established .negated .established .negated .negated .negated).first = .negated ∧ (article23Paragraph1.expected .established .negated .established .negated .negated .negated).third = .established ∧
    (article23Paragraph1.expected .established .established .established .negated .established .established).first = .negated ∧ (article23Paragraph1.expected .established .established .established .negated .established .established).third = .established ∧
    (article23Paragraph1.expected .established .established .established .undetermined .established .established).first = .undetermined ∧ (article23Paragraph1.expected .established .established .established .undetermined .established .established).third = .established ∧
    (article23Paragraph1.expected .established .negated .negated .established .negated .negated).first = .negated ∧ (article23Paragraph1.expected .established .negated .negated .established .negated .negated).third = .established ∧
    (article23Paragraph1.expected .established .established .established .established .negated .established).first = .negated ∧ (article23Paragraph1.expected .established .established .established .established .negated .established).third = .established ∧
    (article23Paragraph1.expected .established .established .established .established .undetermined .established).first = .undetermined ∧ (article23Paragraph1.expected .established .established .established .established .undetermined .established).third = .established ∧
    (article23Paragraph1.expected .established .negated .negated .negated .established .negated).first = .negated ∧ (article23Paragraph1.expected .established .negated .negated .negated .established .negated).third = .established ∧
    (article23Paragraph1.expected .established .established .established .established .established .negated).first = .negated ∧ (article23Paragraph1.expected .established .established .established .established .established .negated).third = .established ∧
    (article23Paragraph1.expected .established .established .established .established .established .undetermined).first = .undetermined ∧ (article23Paragraph1.expected .established .established .established .established .established .undetermined).third = .established ∧
    (article23Paragraph1.expected .established .negated .negated .negated .negated .established).first = .negated ∧ (article23Paragraph1.expected .established .negated .negated .negated .negated .established).third = .established ∧
    article23Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article23Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article23Paragraph1.expected .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article23Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article23Paragraph1.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article23Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article23Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article23Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article23Paragraph1_characterization (subject : FactStatus) (deepenSupplyMarketingReform : FactStatus) (encourageCooperativeFarmerLinkage : FactStatus) (improveMarketOperationMechanism : FactStatus) (strengthenFarmerServiceFunction : FactStatus) (exertCooperativeRole : FactStatus) :
    article23Paragraph1.expected subject deepenSupplyMarketingReform encourageCooperativeFarmerLinkage improveMarketOperationMechanism strengthenFarmerServiceFunction exertCooperativeRole = ⟨(((((subject.and deepenSupplyMarketingReform).and encourageCooperativeFarmerLinkage).and improveMarketOperationMechanism).and strengthenFarmerServiceFunction).and exertCooperativeRole), (subject.and deepenSupplyMarketingReform), (subject.and ((((deepenSupplyMarketingReform.or encourageCooperativeFarmerLinkage).or improveMarketOperationMechanism).or strengthenFarmerServiceFunction).or exertCooperativeRole)), (subject.and exertCooperativeRole)⟩ :=
  rfl


end CnLaw.Semantics.Economic.RuralRevitalization.IndustryIncome

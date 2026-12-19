import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第29、30、31、32、33条 · 文化振兴、文明乡风、公共文化服务、文化遗产保护与乡村文化产业

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰；开放
PR中第1、2、3、5、6、7、8、9条专题、第10、11、
12、13条专题、第15、16、17、18条专题、第19条
第2款、第20条、第21条第1、3款、第22、23条专题
与第24、25、26、27、28条专题不重叠，Issue中无
乡村振兴促进法专题。本专题接续第四章文化振兴
第29至33条全部七款。第74条施行条款按仓库统一
效力事件机制处理，本专题不另写本地日期比较，
待共享效力事件登记覆盖 cn_05_060 后绑定，故不在
本专题范围内。

本专题只核上述七款：第29条新时代文明实践与
农村精神文明建设；第30条文明乡风、良好家风、
淳朴民风与文明乡村；第31条第1款乡村公共文化
体育设施与公共文化服务、第2款农业农村农民
题材文艺创作；第32条第1款农业文化遗产与非物质
文化遗产保护、第2款历史文化名镇名村与传统村落
保护；第33条农业文化展示区、乡村特色文化体育
产业与农村文化市场。每项以主体类别为独立入参
门控，并列行为逐项独立入参；合取与析取为强
克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、
也不污染无关结论。等字列举不穷尽。结论字段
依次为第一至第四项职责或者触发状态；否定只
表示本款该项未触发，不表示其他条文无相应
职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.Culture
open CnLaw CnLaw.Organization

/-- 文化振兴、文明乡风、公共文化服务、文化遗产保护与乡村文化产业结论：第一至第四项职责或者触发状态。 -/
@[legal_model] structure RuralRevitalizationCultureOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article29Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationCultureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 29, "1"⟩, "各级人民政府应当组织开展新时代文明实践活动，加强农村精神文明建设，不断提高乡村社会文明程度。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当组织开展新时代文明实践活动，加强农村精神文明建设，不断提高乡村社会文明程度。"
     scopeNote := "只核第29条第1款：第一项为各级人民政府与组织开展新时代文明实践活动、加强农村精神文明建设、不断提高乡村社会文明程度的合取，第二项为各级人民政府与组织开展新时代文明实践活动的合取，第三项为各级人民政府与3项任一的合取，第四项为各级人民政府与不断提高乡村社会文明程度的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否组织开展新时代文明实践活动", "是否加强农村精神文明建设", "是否不断提高乡村社会文明程度"] },
   fun subject organiseCivilisationPractice strengthenRuralSpiritualCivilisation raiseRuralSocialCivilisation => ⟨(((subject.and organiseCivilisationPractice).and strengthenRuralSpiritualCivilisation).and raiseRuralSocialCivilisation), (subject.and organiseCivilisationPractice), (subject.and ((organiseCivilisationPractice.or strengthenRuralSpiritualCivilisation).or raiseRuralSocialCivilisation)), (subject.and raiseRuralSocialCivilisation)⟩⟩

theorem article29Paragraph1_established :
    article29Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article29Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article29Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article29Paragraph1_gates :
    (article29Paragraph1.expected .negated .established .established .established).first = .negated ∧ (article29Paragraph1.expected .negated .established .established .established).third = .negated ∧
    (article29Paragraph1.expected .undetermined .established .established .established).first = .undetermined ∧
    (article29Paragraph1.expected .established .negated .established .established).first = .negated ∧ (article29Paragraph1.expected .established .negated .established .established).third = .established ∧
    (article29Paragraph1.expected .established .undetermined .established .established).first = .undetermined ∧ (article29Paragraph1.expected .established .undetermined .established .established).third = .established ∧
    (article29Paragraph1.expected .established .established .negated .negated).first = .negated ∧ (article29Paragraph1.expected .established .established .negated .negated).third = .established ∧
    (article29Paragraph1.expected .established .established .negated .established).first = .negated ∧ (article29Paragraph1.expected .established .established .negated .established).third = .established ∧
    (article29Paragraph1.expected .established .established .undetermined .established).first = .undetermined ∧ (article29Paragraph1.expected .established .established .undetermined .established).third = .established ∧
    (article29Paragraph1.expected .established .negated .established .negated).first = .negated ∧ (article29Paragraph1.expected .established .negated .established .negated).third = .established ∧
    (article29Paragraph1.expected .established .established .established .negated).first = .negated ∧ (article29Paragraph1.expected .established .established .established .negated).third = .established ∧
    (article29Paragraph1.expected .established .established .established .undetermined).first = .undetermined ∧ (article29Paragraph1.expected .established .established .established .undetermined).third = .established ∧
    (article29Paragraph1.expected .established .negated .negated .established).first = .negated ∧ (article29Paragraph1.expected .established .negated .negated .established).third = .established ∧
    article29Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article29Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article29Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article29Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article29Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article29Paragraph1.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article29Paragraph1.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article29Paragraph1_characterization (subject : FactStatus) (organiseCivilisationPractice : FactStatus) (strengthenRuralSpiritualCivilisation : FactStatus) (raiseRuralSocialCivilisation : FactStatus) :
    article29Paragraph1.expected subject organiseCivilisationPractice strengthenRuralSpiritualCivilisation raiseRuralSocialCivilisation = ⟨(((subject.and organiseCivilisationPractice).and strengthenRuralSpiritualCivilisation).and raiseRuralSocialCivilisation), (subject.and organiseCivilisationPractice), (subject.and ((organiseCivilisationPractice.or strengthenRuralSpiritualCivilisation).or raiseRuralSocialCivilisation)), (subject.and raiseRuralSocialCivilisation)⟩ :=
  rfl


@[legal_model] def article30Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationCultureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 30, "1"⟩, "各级人民政府应当采取措施丰富农民文化体育生活，倡导科学健康的生产生活方式，发挥村规民约积极作用，普及科学知识，推进移风易俗，破除大操大办、铺张浪费等陈规陋习，提倡孝老爱亲、勤俭节约、诚实守信，促进男女平等，创建文明村镇、文明家庭，培育文明乡风、良好家风、淳朴民风，建设文明乡村。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当采取措施丰富农民文化体育生活，倡导科学健康的生产生活方式，发挥村规民约积极作用，普及科学知识，推进移风易俗，破除大操大办、铺张浪费等陈规陋习，提倡孝老爱亲、勤俭节约、诚实守信，促进男女平等，创建文明村镇、文明家庭，培育文明乡风、良好家风、淳朴民风，建设文明乡村。"
     scopeNote := "只核第30条第1款：第一项为各级人民政府与采取措施丰富农民文化体育生活、倡导科学健康的生产生活方式、发挥村规民约积极作用、普及科学知识、推进移风易俗，破除大操大办、铺张浪费等陈规陋习、提倡孝老爱亲、勤俭节约、诚实守信、促进男女平等、创建文明村镇、文明家庭、培育文明乡风、良好家风、淳朴民风、建设文明乡村的合取，第二项为各级人民政府与采取措施丰富农民文化体育生活的合取，第三项为各级人民政府与10项任一的合取，第四项为各级人民政府与建设文明乡村的合取；等字列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否采取措施丰富农民文化体育生活", "是否倡导科学健康的生产生活方式", "是否发挥村规民约积极作用", "是否普及科学知识", "是否推进移风易俗，破除大操大办、铺张浪费等陈规陋习", "是否提倡孝老爱亲、勤俭节约、诚实守信", "是否促进男女平等", "是否创建文明村镇、文明家庭", "是否培育文明乡风、良好家风、淳朴民风", "是否建设文明乡村"] },
   fun subject enrichFarmersCulturalSportsLife advocateScientificHealthyLifestyle givePlayToVillageRules populariseScientificKnowledge changeCustomsBreakOutdatedHabits advocateFilialThriftHonesty promoteGenderEquality createCivilisedVillagesFamilies cultivateCivilisedCustoms buildCivilisedCountryside => ⟨((((((((((subject.and enrichFarmersCulturalSportsLife).and advocateScientificHealthyLifestyle).and givePlayToVillageRules).and populariseScientificKnowledge).and changeCustomsBreakOutdatedHabits).and advocateFilialThriftHonesty).and promoteGenderEquality).and createCivilisedVillagesFamilies).and cultivateCivilisedCustoms).and buildCivilisedCountryside), (subject.and enrichFarmersCulturalSportsLife), (subject.and (((((((((enrichFarmersCulturalSportsLife.or advocateScientificHealthyLifestyle).or givePlayToVillageRules).or populariseScientificKnowledge).or changeCustomsBreakOutdatedHabits).or advocateFilialThriftHonesty).or promoteGenderEquality).or createCivilisedVillagesFamilies).or cultivateCivilisedCustoms).or buildCivilisedCountryside)), (subject.and buildCivilisedCountryside)⟩⟩

theorem article30Paragraph1_established :
    article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article30Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article30Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article30Paragraph1_gates :
    (article30Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established).first = .negated ∧ (article30Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established).third = .negated ∧
    (article30Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article30Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established).first = .negated ∧ (article30Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established .established).first = .undetermined ∧ (article30Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article30Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established .established).first = .negated ∧ (article30Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .established .undetermined .established .established .established .established .established .established .established .established).first = .undetermined ∧ (article30Paragraph1.expected .established .established .undetermined .established .established .established .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .negated .established .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article30Paragraph1.expected .established .negated .established .negated .negated .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .negated .established .established .established .established .established .established .established).first = .negated ∧ (article30Paragraph1.expected .established .established .established .negated .established .established .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .established .established .undetermined .established .established .established .established .established .established .established).first = .undetermined ∧ (article30Paragraph1.expected .established .established .established .undetermined .established .established .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .negated .negated .established .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article30Paragraph1.expected .established .negated .negated .established .negated .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .negated .established .established .established .established .established .established).first = .negated ∧ (article30Paragraph1.expected .established .established .established .established .negated .established .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .undetermined .established .established .established .established .established .established).first = .undetermined ∧ (article30Paragraph1.expected .established .established .established .established .undetermined .established .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .negated .negated .negated .established .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article30Paragraph1.expected .established .negated .negated .negated .established .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .negated .established .established .established .established .established).first = .negated ∧ (article30Paragraph1.expected .established .established .established .established .established .negated .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article30Paragraph1.expected .established .established .established .established .established .undetermined .established .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .negated .negated .negated .negated .established .negated .negated .negated .negated .negated).first = .negated ∧ (article30Paragraph1.expected .established .negated .negated .negated .negated .established .negated .negated .negated .negated .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .negated .established .established .established .established).first = .negated ∧ (article30Paragraph1.expected .established .established .established .established .established .established .negated .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article30Paragraph1.expected .established .established .established .established .established .established .undetermined .established .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .established .negated .negated .negated .negated).first = .negated ∧ (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .established .negated .negated .negated .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .established .negated .established .established .established).first = .negated ∧ (article30Paragraph1.expected .established .established .established .established .established .established .established .negated .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article30Paragraph1.expected .established .established .established .established .established .established .established .undetermined .established .established .established).third = .established ∧
    (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established .negated .negated .negated).first = .negated ∧ (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established .negated .negated .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .established .established .negated .established .established).first = .negated ∧ (article30Paragraph1.expected .established .established .established .established .established .established .established .established .negated .established .established).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article30Paragraph1.expected .established .established .established .established .established .established .established .established .undetermined .established .established).third = .established ∧
    (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .established .negated .negated).first = .negated ∧ (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .established .negated .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated .established).first = .negated ∧ (article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated .established).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined .established).third = .established ∧
    (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established .negated).first = .negated ∧ (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .negated).first = .negated ∧ (article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .negated).third = .established ∧
    (article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .undetermined).first = .undetermined ∧ (article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .undetermined).third = .established ∧
    (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .established).first = .negated ∧ (article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .established).third = .established ∧
    article30Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article30Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article30Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article30Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article30Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article30Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article30Paragraph1_characterization (subject : FactStatus) (enrichFarmersCulturalSportsLife : FactStatus) (advocateScientificHealthyLifestyle : FactStatus) (givePlayToVillageRules : FactStatus) (populariseScientificKnowledge : FactStatus) (changeCustomsBreakOutdatedHabits : FactStatus) (advocateFilialThriftHonesty : FactStatus) (promoteGenderEquality : FactStatus) (createCivilisedVillagesFamilies : FactStatus) (cultivateCivilisedCustoms : FactStatus) (buildCivilisedCountryside : FactStatus) :
    article30Paragraph1.expected subject enrichFarmersCulturalSportsLife advocateScientificHealthyLifestyle givePlayToVillageRules populariseScientificKnowledge changeCustomsBreakOutdatedHabits advocateFilialThriftHonesty promoteGenderEquality createCivilisedVillagesFamilies cultivateCivilisedCustoms buildCivilisedCountryside = ⟨((((((((((subject.and enrichFarmersCulturalSportsLife).and advocateScientificHealthyLifestyle).and givePlayToVillageRules).and populariseScientificKnowledge).and changeCustomsBreakOutdatedHabits).and advocateFilialThriftHonesty).and promoteGenderEquality).and createCivilisedVillagesFamilies).and cultivateCivilisedCustoms).and buildCivilisedCountryside), (subject.and enrichFarmersCulturalSportsLife), (subject.and (((((((((enrichFarmersCulturalSportsLife.or advocateScientificHealthyLifestyle).or givePlayToVillageRules).or populariseScientificKnowledge).or changeCustomsBreakOutdatedHabits).or advocateFilialThriftHonesty).or promoteGenderEquality).or createCivilisedVillagesFamilies).or cultivateCivilisedCustoms).or buildCivilisedCountryside)), (subject.and buildCivilisedCountryside)⟩ :=
  rfl


@[legal_model] def article31Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationCultureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 31, "1"⟩, "各级人民政府应当健全完善乡村公共文化体育设施网络和服务运行机制，鼓励开展形式多样的农民群众性文化体育、节日民俗等活动，充分利用广播电视、视听网络和书籍报刊，拓展乡村文化服务渠道，提供便利可及的公共文化服务。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当健全完善乡村公共文化体育设施网络和服务运行机制，鼓励开展形式多样的农民群众性文化体育、节日民俗等活动，充分利用广播电视、视听网络和书籍报刊，拓展乡村文化服务渠道，提供便利可及的公共文化服务。"
     scopeNote := "只核第31条第1款：第一项为各级人民政府与健全完善乡村公共文化体育设施网络和服务运行机制、鼓励开展形式多样的农民群众性文化体育、节日民俗等活动、充分利用广播电视、视听网络和书籍报刊、拓展乡村文化服务渠道、提供便利可及的公共文化服务的合取，第二项为各级人民政府与健全完善乡村公共文化体育设施网络和服务运行机制的合取，第三项为各级人民政府与5项任一的合取，第四项为各级人民政府与提供便利可及的公共文化服务的合取；等字列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否健全完善乡村公共文化体育设施网络和服务运行机制", "是否鼓励开展形式多样的农民群众性文化体育、节日民俗等活动", "是否充分利用广播电视、视听网络和书籍报刊", "是否拓展乡村文化服务渠道", "是否提供便利可及的公共文化服务"] },
   fun subject improvePublicCulturalSportsFacilities encourageMassCulturalSportsActivities makeFullUseOfMedia expandRuralCulturalServiceChannels provideAccessiblePublicCulturalServices => ⟨(((((subject.and improvePublicCulturalSportsFacilities).and encourageMassCulturalSportsActivities).and makeFullUseOfMedia).and expandRuralCulturalServiceChannels).and provideAccessiblePublicCulturalServices), (subject.and improvePublicCulturalSportsFacilities), (subject.and ((((improvePublicCulturalSportsFacilities.or encourageMassCulturalSportsActivities).or makeFullUseOfMedia).or expandRuralCulturalServiceChannels).or provideAccessiblePublicCulturalServices)), (subject.and provideAccessiblePublicCulturalServices)⟩⟩

theorem article31Paragraph1_established :
    article31Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article31Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article31Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article31Paragraph1_gates :
    (article31Paragraph1.expected .negated .established .established .established .established .established).first = .negated ∧ (article31Paragraph1.expected .negated .established .established .established .established .established).third = .negated ∧
    (article31Paragraph1.expected .undetermined .established .established .established .established .established).first = .undetermined ∧
    (article31Paragraph1.expected .established .negated .established .established .established .established).first = .negated ∧ (article31Paragraph1.expected .established .negated .established .established .established .established).third = .established ∧
    (article31Paragraph1.expected .established .undetermined .established .established .established .established).first = .undetermined ∧ (article31Paragraph1.expected .established .undetermined .established .established .established .established).third = .established ∧
    (article31Paragraph1.expected .established .established .negated .negated .negated .negated).first = .negated ∧ (article31Paragraph1.expected .established .established .negated .negated .negated .negated).third = .established ∧
    (article31Paragraph1.expected .established .established .negated .established .established .established).first = .negated ∧ (article31Paragraph1.expected .established .established .negated .established .established .established).third = .established ∧
    (article31Paragraph1.expected .established .established .undetermined .established .established .established).first = .undetermined ∧ (article31Paragraph1.expected .established .established .undetermined .established .established .established).third = .established ∧
    (article31Paragraph1.expected .established .negated .established .negated .negated .negated).first = .negated ∧ (article31Paragraph1.expected .established .negated .established .negated .negated .negated).third = .established ∧
    (article31Paragraph1.expected .established .established .established .negated .established .established).first = .negated ∧ (article31Paragraph1.expected .established .established .established .negated .established .established).third = .established ∧
    (article31Paragraph1.expected .established .established .established .undetermined .established .established).first = .undetermined ∧ (article31Paragraph1.expected .established .established .established .undetermined .established .established).third = .established ∧
    (article31Paragraph1.expected .established .negated .negated .established .negated .negated).first = .negated ∧ (article31Paragraph1.expected .established .negated .negated .established .negated .negated).third = .established ∧
    (article31Paragraph1.expected .established .established .established .established .negated .established).first = .negated ∧ (article31Paragraph1.expected .established .established .established .established .negated .established).third = .established ∧
    (article31Paragraph1.expected .established .established .established .established .undetermined .established).first = .undetermined ∧ (article31Paragraph1.expected .established .established .established .established .undetermined .established).third = .established ∧
    (article31Paragraph1.expected .established .negated .negated .negated .established .negated).first = .negated ∧ (article31Paragraph1.expected .established .negated .negated .negated .established .negated).third = .established ∧
    (article31Paragraph1.expected .established .established .established .established .established .negated).first = .negated ∧ (article31Paragraph1.expected .established .established .established .established .established .negated).third = .established ∧
    (article31Paragraph1.expected .established .established .established .established .established .undetermined).first = .undetermined ∧ (article31Paragraph1.expected .established .established .established .established .established .undetermined).third = .established ∧
    (article31Paragraph1.expected .established .negated .negated .negated .negated .established).first = .negated ∧ (article31Paragraph1.expected .established .negated .negated .negated .negated .established).third = .established ∧
    article31Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article31Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article31Paragraph1.expected .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article31Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article31Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article31Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article31Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article31Paragraph1_characterization (subject : FactStatus) (improvePublicCulturalSportsFacilities : FactStatus) (encourageMassCulturalSportsActivities : FactStatus) (makeFullUseOfMedia : FactStatus) (expandRuralCulturalServiceChannels : FactStatus) (provideAccessiblePublicCulturalServices : FactStatus) :
    article31Paragraph1.expected subject improvePublicCulturalSportsFacilities encourageMassCulturalSportsActivities makeFullUseOfMedia expandRuralCulturalServiceChannels provideAccessiblePublicCulturalServices = ⟨(((((subject.and improvePublicCulturalSportsFacilities).and encourageMassCulturalSportsActivities).and makeFullUseOfMedia).and expandRuralCulturalServiceChannels).and provideAccessiblePublicCulturalServices), (subject.and improvePublicCulturalSportsFacilities), (subject.and ((((improvePublicCulturalSportsFacilities.or encourageMassCulturalSportsActivities).or makeFullUseOfMedia).or expandRuralCulturalServiceChannels).or provideAccessiblePublicCulturalServices)), (subject.and provideAccessiblePublicCulturalServices)⟩ :=
  rfl


@[legal_model] def article31Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationCultureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 31, "2"⟩, "各级人民政府应当支持农业农村农民题材文艺创作，鼓励制作反映农民生产生活和乡村振兴实践的优秀文艺作品。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当支持农业农村农民题材文艺创作，鼓励制作反映农民生产生活和乡村振兴实践的优秀文艺作品。"
     scopeNote := "只核第31条第2款：第一项为各级人民政府与支持农业农村农民题材文艺创作、鼓励制作反映农民生产生活和乡村振兴实践的优秀文艺作品的合取，第二项为各级人民政府与支持农业农村农民题材文艺创作的合取，第三项为各级人民政府与2项任一的合取，第四项为各级人民政府与鼓励制作反映农民生产生活和乡村振兴实践的优秀文艺作品的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否支持农业农村农民题材文艺创作", "是否鼓励制作反映农民生产生活和乡村振兴实践的优秀文艺作品"] },
   fun subject supportAgriculturalThemedCreation encourageExcellentWorks => ⟨((subject.and supportAgriculturalThemedCreation).and encourageExcellentWorks), (subject.and supportAgriculturalThemedCreation), (subject.and (supportAgriculturalThemedCreation.or encourageExcellentWorks)), (subject.and encourageExcellentWorks)⟩⟩

theorem article31Paragraph2_established :
    article31Paragraph2.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article31Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article31Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article31Paragraph2_gates :
    (article31Paragraph2.expected .negated .established .established).first = .negated ∧ (article31Paragraph2.expected .negated .established .established).third = .negated ∧
    (article31Paragraph2.expected .undetermined .established .established).first = .undetermined ∧
    (article31Paragraph2.expected .established .negated .established).first = .negated ∧ (article31Paragraph2.expected .established .negated .established).third = .established ∧
    (article31Paragraph2.expected .established .undetermined .established).first = .undetermined ∧ (article31Paragraph2.expected .established .undetermined .established).third = .established ∧
    (article31Paragraph2.expected .established .established .negated).first = .negated ∧ (article31Paragraph2.expected .established .established .negated).third = .established ∧
    (article31Paragraph2.expected .established .established .negated).first = .negated ∧ (article31Paragraph2.expected .established .established .negated).third = .established ∧
    (article31Paragraph2.expected .established .established .undetermined).first = .undetermined ∧ (article31Paragraph2.expected .established .established .undetermined).third = .established ∧
    (article31Paragraph2.expected .established .negated .established).first = .negated ∧ (article31Paragraph2.expected .established .negated .established).third = .established ∧
    article31Paragraph2.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article31Paragraph2.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article31Paragraph2.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article31Paragraph2.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article31Paragraph2.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article31Paragraph2.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article31Paragraph2.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article31Paragraph2_characterization (subject : FactStatus) (supportAgriculturalThemedCreation : FactStatus) (encourageExcellentWorks : FactStatus) :
    article31Paragraph2.expected subject supportAgriculturalThemedCreation encourageExcellentWorks = ⟨((subject.and supportAgriculturalThemedCreation).and encourageExcellentWorks), (subject.and supportAgriculturalThemedCreation), (subject.and (supportAgriculturalThemedCreation.or encourageExcellentWorks)), (subject.and encourageExcellentWorks)⟩ :=
  rfl


@[legal_model] def article32Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationCultureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 32, "1"⟩, "各级人民政府应当采取措施保护农业文化遗产和非物质文化遗产，挖掘优秀农业文化深厚内涵，弘扬红色文化，传承和发展优秀传统文化。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当采取措施保护农业文化遗产和非物质文化遗产，挖掘优秀农业文化深厚内涵，弘扬红色文化，传承和发展优秀传统文化。"
     scopeNote := "只核第32条第1款：第一项为各级人民政府与采取措施保护农业文化遗产和非物质文化遗产、挖掘优秀农业文化深厚内涵、弘扬红色文化、传承和发展优秀传统文化的合取，第二项为各级人民政府与采取措施保护农业文化遗产和非物质文化遗产的合取，第三项为各级人民政府与4项任一的合取，第四项为各级人民政府与传承和发展优秀传统文化的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否采取措施保护农业文化遗产和非物质文化遗产", "是否挖掘优秀农业文化深厚内涵", "是否弘扬红色文化", "是否传承和发展优秀传统文化"] },
   fun subject protectAgriculturalAndIntangibleHeritage exploreAgriculturalCultureConnotation promoteRedCulture inheritDevelopTraditionalCulture => ⟨((((subject.and protectAgriculturalAndIntangibleHeritage).and exploreAgriculturalCultureConnotation).and promoteRedCulture).and inheritDevelopTraditionalCulture), (subject.and protectAgriculturalAndIntangibleHeritage), (subject.and (((protectAgriculturalAndIntangibleHeritage.or exploreAgriculturalCultureConnotation).or promoteRedCulture).or inheritDevelopTraditionalCulture)), (subject.and inheritDevelopTraditionalCulture)⟩⟩

theorem article32Paragraph1_established :
    article32Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article32Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article32Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article32Paragraph1_gates :
    (article32Paragraph1.expected .negated .established .established .established .established).first = .negated ∧ (article32Paragraph1.expected .negated .established .established .established .established).third = .negated ∧
    (article32Paragraph1.expected .undetermined .established .established .established .established).first = .undetermined ∧
    (article32Paragraph1.expected .established .negated .established .established .established).first = .negated ∧ (article32Paragraph1.expected .established .negated .established .established .established).third = .established ∧
    (article32Paragraph1.expected .established .undetermined .established .established .established).first = .undetermined ∧ (article32Paragraph1.expected .established .undetermined .established .established .established).third = .established ∧
    (article32Paragraph1.expected .established .established .negated .negated .negated).first = .negated ∧ (article32Paragraph1.expected .established .established .negated .negated .negated).third = .established ∧
    (article32Paragraph1.expected .established .established .negated .established .established).first = .negated ∧ (article32Paragraph1.expected .established .established .negated .established .established).third = .established ∧
    (article32Paragraph1.expected .established .established .undetermined .established .established).first = .undetermined ∧ (article32Paragraph1.expected .established .established .undetermined .established .established).third = .established ∧
    (article32Paragraph1.expected .established .negated .established .negated .negated).first = .negated ∧ (article32Paragraph1.expected .established .negated .established .negated .negated).third = .established ∧
    (article32Paragraph1.expected .established .established .established .negated .established).first = .negated ∧ (article32Paragraph1.expected .established .established .established .negated .established).third = .established ∧
    (article32Paragraph1.expected .established .established .established .undetermined .established).first = .undetermined ∧ (article32Paragraph1.expected .established .established .established .undetermined .established).third = .established ∧
    (article32Paragraph1.expected .established .negated .negated .established .negated).first = .negated ∧ (article32Paragraph1.expected .established .negated .negated .established .negated).third = .established ∧
    (article32Paragraph1.expected .established .established .established .established .negated).first = .negated ∧ (article32Paragraph1.expected .established .established .established .established .negated).third = .established ∧
    (article32Paragraph1.expected .established .established .established .established .undetermined).first = .undetermined ∧ (article32Paragraph1.expected .established .established .established .established .undetermined).third = .established ∧
    (article32Paragraph1.expected .established .negated .negated .negated .established).first = .negated ∧ (article32Paragraph1.expected .established .negated .negated .negated .established).third = .established ∧
    article32Paragraph1.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article32Paragraph1.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article32Paragraph1.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article32Paragraph1.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article32Paragraph1.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article32Paragraph1.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article32Paragraph1.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article32Paragraph1_characterization (subject : FactStatus) (protectAgriculturalAndIntangibleHeritage : FactStatus) (exploreAgriculturalCultureConnotation : FactStatus) (promoteRedCulture : FactStatus) (inheritDevelopTraditionalCulture : FactStatus) :
    article32Paragraph1.expected subject protectAgriculturalAndIntangibleHeritage exploreAgriculturalCultureConnotation promoteRedCulture inheritDevelopTraditionalCulture = ⟨((((subject.and protectAgriculturalAndIntangibleHeritage).and exploreAgriculturalCultureConnotation).and promoteRedCulture).and inheritDevelopTraditionalCulture), (subject.and protectAgriculturalAndIntangibleHeritage), (subject.and (((protectAgriculturalAndIntangibleHeritage.or exploreAgriculturalCultureConnotation).or promoteRedCulture).or inheritDevelopTraditionalCulture)), (subject.and inheritDevelopTraditionalCulture)⟩ :=
  rfl


@[legal_model] def article32Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationCultureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 32, "2"⟩, "县级以上地方人民政府应当加强对历史文化名镇名村、传统村落和乡村风貌、少数民族特色村寨的保护，开展保护状况监测和评估，采取措施防御和减轻火灾、洪水、地震等灾害。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府应当加强对历史文化名镇名村、传统村落和乡村风貌、少数民族特色村寨的保护，开展保护状况监测和评估，采取措施防御和减轻火灾、洪水、地震等灾害。"
     scopeNote := "只核第32条第2款：第一项为县级以上地方人民政府与加强对历史文化名镇名村、传统村落和乡村风貌、少数民族特色村寨的保护、开展保护状况监测和评估、采取措施防御和减轻火灾、洪水、地震等灾害的合取，第二项为县级以上地方人民政府与加强对历史文化名镇名村、传统村落和乡村风貌、少数民族特色村寨的保护的合取，第三项为县级以上地方人民政府与3项任一的合取，第四项为县级以上地方人民政府与采取措施防御和减轻火灾、洪水、地震等灾害的合取；等字列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为县级以上地方人民政府", "是否加强对历史文化名镇名村、传统村落和乡村风貌、少数民族特色村寨的保护", "是否开展保护状况监测和评估", "是否采取措施防御和减轻火灾、洪水、地震等灾害"] },
   fun subject protectHistoricTownsVillages monitorAssessProtection defendMitigateDisasters => ⟨(((subject.and protectHistoricTownsVillages).and monitorAssessProtection).and defendMitigateDisasters), (subject.and protectHistoricTownsVillages), (subject.and ((protectHistoricTownsVillages.or monitorAssessProtection).or defendMitigateDisasters)), (subject.and defendMitigateDisasters)⟩⟩

theorem article32Paragraph2_established :
    article32Paragraph2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article32Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article32Paragraph2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article32Paragraph2_gates :
    (article32Paragraph2.expected .negated .established .established .established).first = .negated ∧ (article32Paragraph2.expected .negated .established .established .established).third = .negated ∧
    (article32Paragraph2.expected .undetermined .established .established .established).first = .undetermined ∧
    (article32Paragraph2.expected .established .negated .established .established).first = .negated ∧ (article32Paragraph2.expected .established .negated .established .established).third = .established ∧
    (article32Paragraph2.expected .established .undetermined .established .established).first = .undetermined ∧ (article32Paragraph2.expected .established .undetermined .established .established).third = .established ∧
    (article32Paragraph2.expected .established .established .negated .negated).first = .negated ∧ (article32Paragraph2.expected .established .established .negated .negated).third = .established ∧
    (article32Paragraph2.expected .established .established .negated .established).first = .negated ∧ (article32Paragraph2.expected .established .established .negated .established).third = .established ∧
    (article32Paragraph2.expected .established .established .undetermined .established).first = .undetermined ∧ (article32Paragraph2.expected .established .established .undetermined .established).third = .established ∧
    (article32Paragraph2.expected .established .negated .established .negated).first = .negated ∧ (article32Paragraph2.expected .established .negated .established .negated).third = .established ∧
    (article32Paragraph2.expected .established .established .established .negated).first = .negated ∧ (article32Paragraph2.expected .established .established .established .negated).third = .established ∧
    (article32Paragraph2.expected .established .established .established .undetermined).first = .undetermined ∧ (article32Paragraph2.expected .established .established .established .undetermined).third = .established ∧
    (article32Paragraph2.expected .established .negated .negated .established).first = .negated ∧ (article32Paragraph2.expected .established .negated .negated .established).third = .established ∧
    article32Paragraph2.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article32Paragraph2.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article32Paragraph2.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article32Paragraph2.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article32Paragraph2.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article32Paragraph2.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article32Paragraph2.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article32Paragraph2_characterization (subject : FactStatus) (protectHistoricTownsVillages : FactStatus) (monitorAssessProtection : FactStatus) (defendMitigateDisasters : FactStatus) :
    article32Paragraph2.expected subject protectHistoricTownsVillages monitorAssessProtection defendMitigateDisasters = ⟨(((subject.and protectHistoricTownsVillages).and monitorAssessProtection).and defendMitigateDisasters), (subject.and protectHistoricTownsVillages), (subject.and ((protectHistoricTownsVillages.or monitorAssessProtection).or defendMitigateDisasters)), (subject.and defendMitigateDisasters)⟩ :=
  rfl


@[legal_model] def article33Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationCultureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 33, "1"⟩, "县级以上地方人民政府应当坚持规划引导、典型示范，有计划地建设特色鲜明、优势突出的农业文化展示区、文化产业特色村落，发展乡村特色文化体育产业，推动乡村地区传统工艺振兴，积极推动智慧广电乡村建设，活跃繁荣农村文化市场。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府应当坚持规划引导、典型示范，有计划地建设特色鲜明、优势突出的农业文化展示区、文化产业特色村落，发展乡村特色文化体育产业，推动乡村地区传统工艺振兴，积极推动智慧广电乡村建设，活跃繁荣农村文化市场。"
     scopeNote := "只核第33条第1款：第一项为县级以上地方人民政府与坚持规划引导、典型示范、有计划地建设特色鲜明、优势突出的农业文化展示区、文化产业特色村落、发展乡村特色文化体育产业、推动乡村地区传统工艺振兴、积极推动智慧广电乡村建设、活跃繁荣农村文化市场的合取，第二项为县级以上地方人民政府与坚持规划引导、典型示范的合取，第三项为县级以上地方人民政府与6项任一的合取，第四项为县级以上地方人民政府与活跃繁荣农村文化市场的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为县级以上地方人民政府", "是否坚持规划引导、典型示范", "是否有计划地建设特色鲜明、优势突出的农业文化展示区、文化产业特色村落", "是否发展乡村特色文化体育产业", "是否推动乡村地区传统工艺振兴", "是否积极推动智慧广电乡村建设", "是否活跃繁荣农村文化市场"] },
   fun subject adherePlanningGuidanceDemonstration buildAgriculturalCultureZones developRuralCulturalSportsIndustry revitaliseTraditionalCrafts promoteSmartBroadcastingRural invigorateRuralCulturalMarket => ⟨((((((subject.and adherePlanningGuidanceDemonstration).and buildAgriculturalCultureZones).and developRuralCulturalSportsIndustry).and revitaliseTraditionalCrafts).and promoteSmartBroadcastingRural).and invigorateRuralCulturalMarket), (subject.and adherePlanningGuidanceDemonstration), (subject.and (((((adherePlanningGuidanceDemonstration.or buildAgriculturalCultureZones).or developRuralCulturalSportsIndustry).or revitaliseTraditionalCrafts).or promoteSmartBroadcastingRural).or invigorateRuralCulturalMarket)), (subject.and invigorateRuralCulturalMarket)⟩⟩

theorem article33Paragraph1_established :
    article33Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article33Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article33Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article33Paragraph1_gates :
    (article33Paragraph1.expected .negated .established .established .established .established .established .established).first = .negated ∧ (article33Paragraph1.expected .negated .established .established .established .established .established .established).third = .negated ∧
    (article33Paragraph1.expected .undetermined .established .established .established .established .established .established).first = .undetermined ∧
    (article33Paragraph1.expected .established .negated .established .established .established .established .established).first = .negated ∧ (article33Paragraph1.expected .established .negated .established .established .established .established .established).third = .established ∧
    (article33Paragraph1.expected .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article33Paragraph1.expected .established .undetermined .established .established .established .established .established).third = .established ∧
    (article33Paragraph1.expected .established .established .negated .negated .negated .negated .negated).first = .negated ∧ (article33Paragraph1.expected .established .established .negated .negated .negated .negated .negated).third = .established ∧
    (article33Paragraph1.expected .established .established .negated .established .established .established .established).first = .negated ∧ (article33Paragraph1.expected .established .established .negated .established .established .established .established).third = .established ∧
    (article33Paragraph1.expected .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article33Paragraph1.expected .established .established .undetermined .established .established .established .established).third = .established ∧
    (article33Paragraph1.expected .established .negated .established .negated .negated .negated .negated).first = .negated ∧ (article33Paragraph1.expected .established .negated .established .negated .negated .negated .negated).third = .established ∧
    (article33Paragraph1.expected .established .established .established .negated .established .established .established).first = .negated ∧ (article33Paragraph1.expected .established .established .established .negated .established .established .established).third = .established ∧
    (article33Paragraph1.expected .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article33Paragraph1.expected .established .established .established .undetermined .established .established .established).third = .established ∧
    (article33Paragraph1.expected .established .negated .negated .established .negated .negated .negated).first = .negated ∧ (article33Paragraph1.expected .established .negated .negated .established .negated .negated .negated).third = .established ∧
    (article33Paragraph1.expected .established .established .established .established .negated .established .established).first = .negated ∧ (article33Paragraph1.expected .established .established .established .established .negated .established .established).third = .established ∧
    (article33Paragraph1.expected .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article33Paragraph1.expected .established .established .established .established .undetermined .established .established).third = .established ∧
    (article33Paragraph1.expected .established .negated .negated .negated .established .negated .negated).first = .negated ∧ (article33Paragraph1.expected .established .negated .negated .negated .established .negated .negated).third = .established ∧
    (article33Paragraph1.expected .established .established .established .established .established .negated .established).first = .negated ∧ (article33Paragraph1.expected .established .established .established .established .established .negated .established).third = .established ∧
    (article33Paragraph1.expected .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article33Paragraph1.expected .established .established .established .established .established .undetermined .established).third = .established ∧
    (article33Paragraph1.expected .established .negated .negated .negated .negated .established .negated).first = .negated ∧ (article33Paragraph1.expected .established .negated .negated .negated .negated .established .negated).third = .established ∧
    (article33Paragraph1.expected .established .established .established .established .established .established .negated).first = .negated ∧ (article33Paragraph1.expected .established .established .established .established .established .established .negated).third = .established ∧
    (article33Paragraph1.expected .established .established .established .established .established .established .undetermined).first = .undetermined ∧ (article33Paragraph1.expected .established .established .established .established .established .established .undetermined).third = .established ∧
    (article33Paragraph1.expected .established .negated .negated .negated .negated .negated .established).first = .negated ∧ (article33Paragraph1.expected .established .negated .negated .negated .negated .negated .established).third = .established ∧
    article33Paragraph1.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article33Paragraph1.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article33Paragraph1.expected .established .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article33Paragraph1.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article33Paragraph1.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article33Paragraph1.expected .established .established .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article33Paragraph1.expected .established .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article33Paragraph1_characterization (subject : FactStatus) (adherePlanningGuidanceDemonstration : FactStatus) (buildAgriculturalCultureZones : FactStatus) (developRuralCulturalSportsIndustry : FactStatus) (revitaliseTraditionalCrafts : FactStatus) (promoteSmartBroadcastingRural : FactStatus) (invigorateRuralCulturalMarket : FactStatus) :
    article33Paragraph1.expected subject adherePlanningGuidanceDemonstration buildAgriculturalCultureZones developRuralCulturalSportsIndustry revitaliseTraditionalCrafts promoteSmartBroadcastingRural invigorateRuralCulturalMarket = ⟨((((((subject.and adherePlanningGuidanceDemonstration).and buildAgriculturalCultureZones).and developRuralCulturalSportsIndustry).and revitaliseTraditionalCrafts).and promoteSmartBroadcastingRural).and invigorateRuralCulturalMarket), (subject.and adherePlanningGuidanceDemonstration), (subject.and (((((adherePlanningGuidanceDemonstration.or buildAgriculturalCultureZones).or developRuralCulturalSportsIndustry).or revitaliseTraditionalCrafts).or promoteSmartBroadcastingRural).or invigorateRuralCulturalMarket)), (subject.and invigorateRuralCulturalMarket)⟩ :=
  rfl


end CnLaw.Semantics.Economic.RuralRevitalization.Culture

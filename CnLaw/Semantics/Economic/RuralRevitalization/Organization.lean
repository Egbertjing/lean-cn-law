import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第41、42、43、44、45、46条 · 乡村治理体制、村民自治、干部队伍、基层管理、群众性自治组织与集体经济组织

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰；开放PR中
第1、2、3、5、6、7、8、9条专题、第10、11、12、13条
专题、第15、16、17、18条专题、第19条第2款、第20条、
第21条第1、3款、第22、23条专题、第24、25、26、27、28条
专题、第29、30、31、32、33条专题与第34、35、36、37、
39、40条专题不重叠，Issue中无乡村振兴促进法专题。
本专题接续第六章组织振兴第41、42、43、44、45、46条
全部八款。第74条施行条款按仓库统一效力事件机制
处理，本专题不另写本地日期比较，待共享效力事件
登记覆盖 cn_05_060 后绑定，故不在本专题范围内。
第41条第1款镜像规范层引文自「建立健全」起，主体
「国家」取自该规范节点主体字段，引文未补造主语。

本专题只核上述八款：第41条第1款现代乡村社会治理
体制、乡村社会治理体系与善治乡村，第2款乡镇
人民政府能力建设与三个中心；第42条村民委员会、
农村集体经济组织等在乡镇党委和村党组织领导下
实行村民自治、发展集体所有制经济、维护农民合法
权益与接受村民监督；第43条农业农村工作干部队伍
机制、选拔、能力、待遇保障与队伍建设；第44条
基层管理体制、乡镇机构、乡村干部培训、基层服务
体系与治理基础；第45条农村基层群众性自治组织
建设、民主决策、村务公开与村民四自能力；第46条
第1款农村集体经济组织作用与独立运营、第2款多种
经营主体与社会化服务体系。每项以主体类别为独立
入参门控，并列行为逐项独立入参；合取与析取为强
克莱尼语义，任一析取分支确立时析取即确立，未定
只在可能影响结果时传播、不塌陷为否定、也不污染
无关结论。等字列举不穷尽。结论字段依次为第一至
第四项职责状态；否定只表示本款该项未触发，不表示
其他条文无相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.Organization
open CnLaw CnLaw.Organization

/-- 乡村治理体制、村民自治、干部队伍、基层管理、群众性自治组织与集体经济组织结论：第一至第四项职责状态。 -/
@[legal_model] structure RuralRevitalizationOrganizationOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article41Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationOrganizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 41, "1"⟩, "建立健全党委领导、政府负责、民主协商、社会协同、公众参与、法治保障、科技支撑的现代乡村社会治理体制和自治、法治、德治相结合的乡村社会治理体系，建设充满活力、和谐有序的善治乡村。"⟩
     methods := [.literal]
     conclusion := "建立健全党委领导、政府负责、民主协商、社会协同、公众参与、法治保障、科技支撑的现代乡村社会治理体制和自治、法治、德治相结合的乡村社会治理体系，建设充满活力、和谐有序的善治乡村。"
     scopeNote := "只核第41条第1款：第一项为国家与建立健全党委领导、政府负责、民主协商、社会协同、公众参与、法治保障、科技支撑的现代乡村社会治理体制、建立健全自治、法治、德治相结合的乡村社会治理体系、建设充满活力、和谐有序的善治乡村的合取，第二项为国家与建立健全党委领导、政府负责、民主协商、社会协同、公众参与、法治保障、科技支撑的现代乡村社会治理体制的合取，第三项为国家与3项任一的合取，第四项为国家与建设充满活力、和谐有序的善治乡村的合取；镜像规范层引文自「建立健全」起、主体「国家」取自该规范节点主体字段，引文未补造主语；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否建立健全党委领导、政府负责、民主协商、社会协同、公众参与、法治保障、科技支撑的现代乡村社会治理体制", "是否建立健全自治、法治、德治相结合的乡村社会治理体系", "是否建设充满活力、和谐有序的善治乡村"] },
   fun subject establishModernRuralGovernanceSystem establishRuralGovernanceSystem buildWellGovernedCountryside => ⟨(((subject.and establishModernRuralGovernanceSystem).and establishRuralGovernanceSystem).and buildWellGovernedCountryside), (subject.and establishModernRuralGovernanceSystem), (subject.and ((establishModernRuralGovernanceSystem.or establishRuralGovernanceSystem).or buildWellGovernedCountryside)), (subject.and buildWellGovernedCountryside)⟩⟩


theorem article41Paragraph1_established :
    article41Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article41Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article41Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article41Paragraph1_gates :
    (article41Paragraph1.expected .negated .established .established .established).first = .negated ∧
    (article41Paragraph1.expected .negated .established .established .established).third = .negated ∧
    (article41Paragraph1.expected .undetermined .established .established .established).first = .undetermined ∧
    (article41Paragraph1.expected .established .negated .established .established).first = .negated ∧
    (article41Paragraph1.expected .established .negated .established .established).third = .established ∧
    (article41Paragraph1.expected .established .negated .established .established).second = .negated ∧
    (article41Paragraph1.expected .established .undetermined .established .established).first = .undetermined ∧
    (article41Paragraph1.expected .established .undetermined .established .established).third = .established ∧
    (article41Paragraph1.expected .established .undetermined .established .established).second = .undetermined ∧
    (article41Paragraph1.expected .established .established .negated .negated).first = .negated ∧
    (article41Paragraph1.expected .established .established .negated .negated).third = .established ∧
    (article41Paragraph1.expected .established .established .negated .negated).second = .established ∧
    (article41Paragraph1.expected .established .established .negated .established).first = .negated ∧
    (article41Paragraph1.expected .established .established .negated .established).third = .established ∧
    (article41Paragraph1.expected .established .established .undetermined .established).first = .undetermined ∧
    (article41Paragraph1.expected .established .established .undetermined .established).third = .established ∧
    (article41Paragraph1.expected .established .negated .established .negated).first = .negated ∧
    (article41Paragraph1.expected .established .negated .established .negated).third = .established ∧
    (article41Paragraph1.expected .established .established .established .negated).first = .negated ∧
    (article41Paragraph1.expected .established .established .established .negated).third = .established ∧
    (article41Paragraph1.expected .established .established .established .negated).fourth = .negated ∧
    (article41Paragraph1.expected .established .established .established .undetermined).first = .undetermined ∧
    (article41Paragraph1.expected .established .established .established .undetermined).third = .established ∧
    (article41Paragraph1.expected .established .established .established .undetermined).fourth = .undetermined ∧
    (article41Paragraph1.expected .established .negated .negated .established).first = .negated ∧
    (article41Paragraph1.expected .established .negated .negated .established).third = .established ∧
    (article41Paragraph1.expected .established .negated .negated .established).fourth = .established ∧
    article41Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article41Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article41Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article41Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article41Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article41Paragraph1.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article41Paragraph1.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article41Paragraph1_characterization (subject : FactStatus) (establishModernRuralGovernanceSystem : FactStatus) (establishRuralGovernanceSystem : FactStatus) (buildWellGovernedCountryside : FactStatus) :
    article41Paragraph1.expected subject establishModernRuralGovernanceSystem establishRuralGovernanceSystem buildWellGovernedCountryside = ⟨(((subject.and establishModernRuralGovernanceSystem).and establishRuralGovernanceSystem).and buildWellGovernedCountryside), (subject.and establishModernRuralGovernanceSystem), (subject.and ((establishModernRuralGovernanceSystem.or establishRuralGovernanceSystem).or buildWellGovernedCountryside)), (subject.and buildWellGovernedCountryside)⟩ :=
  rfl


@[legal_model] def article41Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationOrganizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 41, "2"⟩, "地方各级人民政府应当加强乡镇人民政府社会管理和服务能力建设，把乡镇建成乡村治理中心、农村服务中心、乡村经济中心。"⟩
     methods := [.literal]
     conclusion := "地方各级人民政府应当加强乡镇人民政府社会管理和服务能力建设，把乡镇建成乡村治理中心、农村服务中心、乡村经济中心。"
     scopeNote := "只核第41条第2款：第一项为地方各级人民政府与加强乡镇人民政府社会管理和服务能力建设、把乡镇建成乡村治理中心、把乡镇建成农村服务中心、把乡镇建成乡村经济中心的合取，第二项为地方各级人民政府与加强乡镇人民政府社会管理和服务能力建设的合取，第三项为地方各级人民政府与4项任一的合取，第四项为地方各级人民政府与把乡镇建成乡村经济中心的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为地方各级人民政府", "是否加强乡镇人民政府社会管理和服务能力建设", "是否把乡镇建成乡村治理中心", "是否把乡镇建成农村服务中心", "是否把乡镇建成乡村经济中心"] },
   fun subject strengthenTownshipGovernanceServiceCapacity buildTownshipRuralGovernanceCentre buildTownshipRuralServiceCentre buildTownshipRuralEconomicCentre => ⟨((((subject.and strengthenTownshipGovernanceServiceCapacity).and buildTownshipRuralGovernanceCentre).and buildTownshipRuralServiceCentre).and buildTownshipRuralEconomicCentre), (subject.and strengthenTownshipGovernanceServiceCapacity), (subject.and (((strengthenTownshipGovernanceServiceCapacity.or buildTownshipRuralGovernanceCentre).or buildTownshipRuralServiceCentre).or buildTownshipRuralEconomicCentre)), (subject.and buildTownshipRuralEconomicCentre)⟩⟩


theorem article41Paragraph2_established :
    article41Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article41Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article41Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article41Paragraph2_gates :
    (article41Paragraph2.expected .negated .established .established .established .established).first = .negated ∧
    (article41Paragraph2.expected .negated .established .established .established .established).third = .negated ∧
    (article41Paragraph2.expected .undetermined .established .established .established .established).first = .undetermined ∧
    (article41Paragraph2.expected .established .negated .established .established .established).first = .negated ∧
    (article41Paragraph2.expected .established .negated .established .established .established).third = .established ∧
    (article41Paragraph2.expected .established .negated .established .established .established).second = .negated ∧
    (article41Paragraph2.expected .established .undetermined .established .established .established).first = .undetermined ∧
    (article41Paragraph2.expected .established .undetermined .established .established .established).third = .established ∧
    (article41Paragraph2.expected .established .undetermined .established .established .established).second = .undetermined ∧
    (article41Paragraph2.expected .established .established .negated .negated .negated).first = .negated ∧
    (article41Paragraph2.expected .established .established .negated .negated .negated).third = .established ∧
    (article41Paragraph2.expected .established .established .negated .negated .negated).second = .established ∧
    (article41Paragraph2.expected .established .established .negated .established .established).first = .negated ∧
    (article41Paragraph2.expected .established .established .negated .established .established).third = .established ∧
    (article41Paragraph2.expected .established .established .undetermined .established .established).first = .undetermined ∧
    (article41Paragraph2.expected .established .established .undetermined .established .established).third = .established ∧
    (article41Paragraph2.expected .established .negated .established .negated .negated).first = .negated ∧
    (article41Paragraph2.expected .established .negated .established .negated .negated).third = .established ∧
    (article41Paragraph2.expected .established .established .established .negated .established).first = .negated ∧
    (article41Paragraph2.expected .established .established .established .negated .established).third = .established ∧
    (article41Paragraph2.expected .established .established .established .undetermined .established).first = .undetermined ∧
    (article41Paragraph2.expected .established .established .established .undetermined .established).third = .established ∧
    (article41Paragraph2.expected .established .negated .negated .established .negated).first = .negated ∧
    (article41Paragraph2.expected .established .negated .negated .established .negated).third = .established ∧
    (article41Paragraph2.expected .established .established .established .established .negated).first = .negated ∧
    (article41Paragraph2.expected .established .established .established .established .negated).third = .established ∧
    (article41Paragraph2.expected .established .established .established .established .negated).fourth = .negated ∧
    (article41Paragraph2.expected .established .established .established .established .undetermined).first = .undetermined ∧
    (article41Paragraph2.expected .established .established .established .established .undetermined).third = .established ∧
    (article41Paragraph2.expected .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article41Paragraph2.expected .established .negated .negated .negated .established).first = .negated ∧
    (article41Paragraph2.expected .established .negated .negated .negated .established).third = .established ∧
    (article41Paragraph2.expected .established .negated .negated .negated .established).fourth = .established ∧
    article41Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article41Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article41Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article41Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article41Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article41Paragraph2.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article41Paragraph2.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article41Paragraph2_characterization (subject : FactStatus) (strengthenTownshipGovernanceServiceCapacity : FactStatus) (buildTownshipRuralGovernanceCentre : FactStatus) (buildTownshipRuralServiceCentre : FactStatus) (buildTownshipRuralEconomicCentre : FactStatus) :
    article41Paragraph2.expected subject strengthenTownshipGovernanceServiceCapacity buildTownshipRuralGovernanceCentre buildTownshipRuralServiceCentre buildTownshipRuralEconomicCentre = ⟨((((subject.and strengthenTownshipGovernanceServiceCapacity).and buildTownshipRuralGovernanceCentre).and buildTownshipRuralServiceCentre).and buildTownshipRuralEconomicCentre), (subject.and strengthenTownshipGovernanceServiceCapacity), (subject.and (((strengthenTownshipGovernanceServiceCapacity.or buildTownshipRuralGovernanceCentre).or buildTownshipRuralServiceCentre).or buildTownshipRuralEconomicCentre)), (subject.and buildTownshipRuralEconomicCentre)⟩ :=
  rfl


@[legal_model] def article42Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationOrganizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 42, "1"⟩, "村民委员会、农村集体经济组织等应当在乡镇党委和村党组织的领导下，实行村民自治，发展集体所有制经济，维护农民合法权益，并应当接受村民监督。"⟩
     methods := [.literal]
     conclusion := "村民委员会、农村集体经济组织等应当在乡镇党委和村党组织的领导下，实行村民自治，发展集体所有制经济，维护农民合法权益，并应当接受村民监督。"
     scopeNote := "只核第42条第1款：第一项为村民委员会、农村集体经济组织等与在乡镇党委和村党组织的领导下、实行村民自治、发展集体所有制经济、维护农民合法权益、接受村民监督的合取，第二项为村民委员会、农村集体经济组织等与在乡镇党委和村党组织的领导下的合取，第三项为村民委员会、农村集体经济组织等与5项任一的合取，第四项为村民委员会、农村集体经济组织等与接受村民监督的合取；主体列举带等字不穷尽，第一项为领导下这一前提条件；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为村民委员会、农村集体经济组织等", "是否在乡镇党委和村党组织的领导下", "是否实行村民自治", "是否发展集体所有制经济", "是否维护农民合法权益", "是否接受村民监督"] },
   fun subject underTownshipAndVillagePartyLeadership practiseVillagerSelfGovernance developCollectiveOwnershipEconomy safeguardFarmersLawfulRights acceptVillagerSupervision => ⟨(((((subject.and underTownshipAndVillagePartyLeadership).and practiseVillagerSelfGovernance).and developCollectiveOwnershipEconomy).and safeguardFarmersLawfulRights).and acceptVillagerSupervision), (subject.and underTownshipAndVillagePartyLeadership), (subject.and ((((underTownshipAndVillagePartyLeadership.or practiseVillagerSelfGovernance).or developCollectiveOwnershipEconomy).or safeguardFarmersLawfulRights).or acceptVillagerSupervision)), (subject.and acceptVillagerSupervision)⟩⟩


theorem article42Paragraph1_established :
    article42Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article42Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article42Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article42Paragraph1_gates :
    (article42Paragraph1.expected .negated .established .established .established .established .established).first = .negated ∧
    (article42Paragraph1.expected .negated .established .established .established .established .established).third = .negated ∧
    (article42Paragraph1.expected .undetermined .established .established .established .established .established).first = .undetermined ∧
    (article42Paragraph1.expected .established .negated .established .established .established .established).first = .negated ∧
    (article42Paragraph1.expected .established .negated .established .established .established .established).third = .established ∧
    (article42Paragraph1.expected .established .negated .established .established .established .established).second = .negated ∧
    (article42Paragraph1.expected .established .undetermined .established .established .established .established).first = .undetermined ∧
    (article42Paragraph1.expected .established .undetermined .established .established .established .established).third = .established ∧
    (article42Paragraph1.expected .established .undetermined .established .established .established .established).second = .undetermined ∧
    (article42Paragraph1.expected .established .established .negated .negated .negated .negated).first = .negated ∧
    (article42Paragraph1.expected .established .established .negated .negated .negated .negated).third = .established ∧
    (article42Paragraph1.expected .established .established .negated .negated .negated .negated).second = .established ∧
    (article42Paragraph1.expected .established .established .negated .established .established .established).first = .negated ∧
    (article42Paragraph1.expected .established .established .negated .established .established .established).third = .established ∧
    (article42Paragraph1.expected .established .established .undetermined .established .established .established).first = .undetermined ∧
    (article42Paragraph1.expected .established .established .undetermined .established .established .established).third = .established ∧
    (article42Paragraph1.expected .established .negated .established .negated .negated .negated).first = .negated ∧
    (article42Paragraph1.expected .established .negated .established .negated .negated .negated).third = .established ∧
    (article42Paragraph1.expected .established .established .established .negated .established .established).first = .negated ∧
    (article42Paragraph1.expected .established .established .established .negated .established .established).third = .established ∧
    (article42Paragraph1.expected .established .established .established .undetermined .established .established).first = .undetermined ∧
    (article42Paragraph1.expected .established .established .established .undetermined .established .established).third = .established ∧
    (article42Paragraph1.expected .established .negated .negated .established .negated .negated).first = .negated ∧
    (article42Paragraph1.expected .established .negated .negated .established .negated .negated).third = .established ∧
    (article42Paragraph1.expected .established .established .established .established .negated .established).first = .negated ∧
    (article42Paragraph1.expected .established .established .established .established .negated .established).third = .established ∧
    (article42Paragraph1.expected .established .established .established .established .undetermined .established).first = .undetermined ∧
    (article42Paragraph1.expected .established .established .established .established .undetermined .established).third = .established ∧
    (article42Paragraph1.expected .established .negated .negated .negated .established .negated).first = .negated ∧
    (article42Paragraph1.expected .established .negated .negated .negated .established .negated).third = .established ∧
    (article42Paragraph1.expected .established .established .established .established .established .negated).first = .negated ∧
    (article42Paragraph1.expected .established .established .established .established .established .negated).third = .established ∧
    (article42Paragraph1.expected .established .established .established .established .established .negated).fourth = .negated ∧
    (article42Paragraph1.expected .established .established .established .established .established .undetermined).first = .undetermined ∧
    (article42Paragraph1.expected .established .established .established .established .established .undetermined).third = .established ∧
    (article42Paragraph1.expected .established .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article42Paragraph1.expected .established .negated .negated .negated .negated .established).first = .negated ∧
    (article42Paragraph1.expected .established .negated .negated .negated .negated .established).third = .established ∧
    (article42Paragraph1.expected .established .negated .negated .negated .negated .established).fourth = .established ∧
    article42Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article42Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article42Paragraph1.expected .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article42Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article42Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article42Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article42Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article42Paragraph1_characterization (subject : FactStatus) (underTownshipAndVillagePartyLeadership : FactStatus) (practiseVillagerSelfGovernance : FactStatus) (developCollectiveOwnershipEconomy : FactStatus) (safeguardFarmersLawfulRights : FactStatus) (acceptVillagerSupervision : FactStatus) :
    article42Paragraph1.expected subject underTownshipAndVillagePartyLeadership practiseVillagerSelfGovernance developCollectiveOwnershipEconomy safeguardFarmersLawfulRights acceptVillagerSupervision = ⟨(((((subject.and underTownshipAndVillagePartyLeadership).and practiseVillagerSelfGovernance).and developCollectiveOwnershipEconomy).and safeguardFarmersLawfulRights).and acceptVillagerSupervision), (subject.and underTownshipAndVillagePartyLeadership), (subject.and ((((underTownshipAndVillagePartyLeadership.or practiseVillagerSelfGovernance).or developCollectiveOwnershipEconomy).or safeguardFarmersLawfulRights).or acceptVillagerSupervision)), (subject.and acceptVillagerSupervision)⟩ :=
  rfl


@[legal_model] def article43Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationOrganizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 43, "1"⟩, "国家建立健全农业农村工作干部队伍的培养、配备、使用、管理机制，选拔优秀干部充实到农业农村工作干部队伍，采取措施提高农业农村工作干部队伍的能力和水平，落实农村基层干部相关待遇保障，建设懂农业、爱农村、爱农民的农业农村工作干部队伍。"⟩
     methods := [.literal]
     conclusion := "国家建立健全农业农村工作干部队伍的培养、配备、使用、管理机制，选拔优秀干部充实到农业农村工作干部队伍，采取措施提高农业农村工作干部队伍的能力和水平，落实农村基层干部相关待遇保障，建设懂农业、爱农村、爱农民的农业农村工作干部队伍。"
     scopeNote := "只核第43条第1款：第一项为国家与建立健全农业农村工作干部队伍的培养、配备、使用、管理机制、选拔优秀干部充实到农业农村工作干部队伍、采取措施提高农业农村工作干部队伍的能力和水平、落实农村基层干部相关待遇保障、建设懂农业、爱农村、爱农民的农业农村工作干部队伍的合取，第二项为国家与建立健全农业农村工作干部队伍的培养、配备、使用、管理机制的合取，第三项为国家与5项任一的合取，第四项为国家与建设懂农业、爱农村、爱农民的农业农村工作干部队伍的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否建立健全农业农村工作干部队伍的培养、配备、使用、管理机制", "是否选拔优秀干部充实到农业农村工作干部队伍", "是否采取措施提高农业农村工作干部队伍的能力和水平", "是否落实农村基层干部相关待遇保障", "是否建设懂农业、爱农村、爱农民的农业农村工作干部队伍"] },
   fun subject establishCadreTrainingAllocationUseManagementMechanism selectOutstandingCadres improveCadreCapacityLevel implementGrassrootsCadreTreatmentSafeguards buildCadreTeamUnderstandingAgriculture => ⟨(((((subject.and establishCadreTrainingAllocationUseManagementMechanism).and selectOutstandingCadres).and improveCadreCapacityLevel).and implementGrassrootsCadreTreatmentSafeguards).and buildCadreTeamUnderstandingAgriculture), (subject.and establishCadreTrainingAllocationUseManagementMechanism), (subject.and ((((establishCadreTrainingAllocationUseManagementMechanism.or selectOutstandingCadres).or improveCadreCapacityLevel).or implementGrassrootsCadreTreatmentSafeguards).or buildCadreTeamUnderstandingAgriculture)), (subject.and buildCadreTeamUnderstandingAgriculture)⟩⟩


theorem article43Paragraph1_established :
    article43Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article43Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article43Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article43Paragraph1_gates :
    (article43Paragraph1.expected .negated .established .established .established .established .established).first = .negated ∧
    (article43Paragraph1.expected .negated .established .established .established .established .established).third = .negated ∧
    (article43Paragraph1.expected .undetermined .established .established .established .established .established).first = .undetermined ∧
    (article43Paragraph1.expected .established .negated .established .established .established .established).first = .negated ∧
    (article43Paragraph1.expected .established .negated .established .established .established .established).third = .established ∧
    (article43Paragraph1.expected .established .negated .established .established .established .established).second = .negated ∧
    (article43Paragraph1.expected .established .undetermined .established .established .established .established).first = .undetermined ∧
    (article43Paragraph1.expected .established .undetermined .established .established .established .established).third = .established ∧
    (article43Paragraph1.expected .established .undetermined .established .established .established .established).second = .undetermined ∧
    (article43Paragraph1.expected .established .established .negated .negated .negated .negated).first = .negated ∧
    (article43Paragraph1.expected .established .established .negated .negated .negated .negated).third = .established ∧
    (article43Paragraph1.expected .established .established .negated .negated .negated .negated).second = .established ∧
    (article43Paragraph1.expected .established .established .negated .established .established .established).first = .negated ∧
    (article43Paragraph1.expected .established .established .negated .established .established .established).third = .established ∧
    (article43Paragraph1.expected .established .established .undetermined .established .established .established).first = .undetermined ∧
    (article43Paragraph1.expected .established .established .undetermined .established .established .established).third = .established ∧
    (article43Paragraph1.expected .established .negated .established .negated .negated .negated).first = .negated ∧
    (article43Paragraph1.expected .established .negated .established .negated .negated .negated).third = .established ∧
    (article43Paragraph1.expected .established .established .established .negated .established .established).first = .negated ∧
    (article43Paragraph1.expected .established .established .established .negated .established .established).third = .established ∧
    (article43Paragraph1.expected .established .established .established .undetermined .established .established).first = .undetermined ∧
    (article43Paragraph1.expected .established .established .established .undetermined .established .established).third = .established ∧
    (article43Paragraph1.expected .established .negated .negated .established .negated .negated).first = .negated ∧
    (article43Paragraph1.expected .established .negated .negated .established .negated .negated).third = .established ∧
    (article43Paragraph1.expected .established .established .established .established .negated .established).first = .negated ∧
    (article43Paragraph1.expected .established .established .established .established .negated .established).third = .established ∧
    (article43Paragraph1.expected .established .established .established .established .undetermined .established).first = .undetermined ∧
    (article43Paragraph1.expected .established .established .established .established .undetermined .established).third = .established ∧
    (article43Paragraph1.expected .established .negated .negated .negated .established .negated).first = .negated ∧
    (article43Paragraph1.expected .established .negated .negated .negated .established .negated).third = .established ∧
    (article43Paragraph1.expected .established .established .established .established .established .negated).first = .negated ∧
    (article43Paragraph1.expected .established .established .established .established .established .negated).third = .established ∧
    (article43Paragraph1.expected .established .established .established .established .established .negated).fourth = .negated ∧
    (article43Paragraph1.expected .established .established .established .established .established .undetermined).first = .undetermined ∧
    (article43Paragraph1.expected .established .established .established .established .established .undetermined).third = .established ∧
    (article43Paragraph1.expected .established .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article43Paragraph1.expected .established .negated .negated .negated .negated .established).first = .negated ∧
    (article43Paragraph1.expected .established .negated .negated .negated .negated .established).third = .established ∧
    (article43Paragraph1.expected .established .negated .negated .negated .negated .established).fourth = .established ∧
    article43Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article43Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article43Paragraph1.expected .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article43Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article43Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article43Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article43Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article43Paragraph1_characterization (subject : FactStatus) (establishCadreTrainingAllocationUseManagementMechanism : FactStatus) (selectOutstandingCadres : FactStatus) (improveCadreCapacityLevel : FactStatus) (implementGrassrootsCadreTreatmentSafeguards : FactStatus) (buildCadreTeamUnderstandingAgriculture : FactStatus) :
    article43Paragraph1.expected subject establishCadreTrainingAllocationUseManagementMechanism selectOutstandingCadres improveCadreCapacityLevel implementGrassrootsCadreTreatmentSafeguards buildCadreTeamUnderstandingAgriculture = ⟨(((((subject.and establishCadreTrainingAllocationUseManagementMechanism).and selectOutstandingCadres).and improveCadreCapacityLevel).and implementGrassrootsCadreTreatmentSafeguards).and buildCadreTeamUnderstandingAgriculture), (subject.and establishCadreTrainingAllocationUseManagementMechanism), (subject.and ((((establishCadreTrainingAllocationUseManagementMechanism.or selectOutstandingCadres).or improveCadreCapacityLevel).or implementGrassrootsCadreTreatmentSafeguards).or buildCadreTeamUnderstandingAgriculture)), (subject.and buildCadreTeamUnderstandingAgriculture)⟩ :=
  rfl


@[legal_model] def article44Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationOrganizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 44, "1"⟩, "地方各级人民政府应当构建简约高效的基层管理体制，科学设置乡镇机构，加强乡村干部培训，健全农村基层服务体系，夯实乡村治理基础。"⟩
     methods := [.literal]
     conclusion := "地方各级人民政府应当构建简约高效的基层管理体制，科学设置乡镇机构，加强乡村干部培训，健全农村基层服务体系，夯实乡村治理基础。"
     scopeNote := "只核第44条第1款：第一项为地方各级人民政府与构建简约高效的基层管理体制、科学设置乡镇机构、加强乡村干部培训、健全农村基层服务体系、夯实乡村治理基础的合取，第二项为地方各级人民政府与构建简约高效的基层管理体制的合取，第三项为地方各级人民政府与5项任一的合取，第四项为地方各级人民政府与夯实乡村治理基础的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为地方各级人民政府", "是否构建简约高效的基层管理体制", "是否科学设置乡镇机构", "是否加强乡村干部培训", "是否健全农村基层服务体系", "是否夯实乡村治理基础"] },
   fun subject buildStreamlinedEfficientGrassrootsManagement scientificallySetTownshipInstitutions strengthenRuralCadreTraining improveRuralGrassrootsServiceSystem consolidateRuralGovernanceFoundation => ⟨(((((subject.and buildStreamlinedEfficientGrassrootsManagement).and scientificallySetTownshipInstitutions).and strengthenRuralCadreTraining).and improveRuralGrassrootsServiceSystem).and consolidateRuralGovernanceFoundation), (subject.and buildStreamlinedEfficientGrassrootsManagement), (subject.and ((((buildStreamlinedEfficientGrassrootsManagement.or scientificallySetTownshipInstitutions).or strengthenRuralCadreTraining).or improveRuralGrassrootsServiceSystem).or consolidateRuralGovernanceFoundation)), (subject.and consolidateRuralGovernanceFoundation)⟩⟩


theorem article44Paragraph1_established :
    article44Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article44Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article44Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article44Paragraph1_gates :
    (article44Paragraph1.expected .negated .established .established .established .established .established).first = .negated ∧
    (article44Paragraph1.expected .negated .established .established .established .established .established).third = .negated ∧
    (article44Paragraph1.expected .undetermined .established .established .established .established .established).first = .undetermined ∧
    (article44Paragraph1.expected .established .negated .established .established .established .established).first = .negated ∧
    (article44Paragraph1.expected .established .negated .established .established .established .established).third = .established ∧
    (article44Paragraph1.expected .established .negated .established .established .established .established).second = .negated ∧
    (article44Paragraph1.expected .established .undetermined .established .established .established .established).first = .undetermined ∧
    (article44Paragraph1.expected .established .undetermined .established .established .established .established).third = .established ∧
    (article44Paragraph1.expected .established .undetermined .established .established .established .established).second = .undetermined ∧
    (article44Paragraph1.expected .established .established .negated .negated .negated .negated).first = .negated ∧
    (article44Paragraph1.expected .established .established .negated .negated .negated .negated).third = .established ∧
    (article44Paragraph1.expected .established .established .negated .negated .negated .negated).second = .established ∧
    (article44Paragraph1.expected .established .established .negated .established .established .established).first = .negated ∧
    (article44Paragraph1.expected .established .established .negated .established .established .established).third = .established ∧
    (article44Paragraph1.expected .established .established .undetermined .established .established .established).first = .undetermined ∧
    (article44Paragraph1.expected .established .established .undetermined .established .established .established).third = .established ∧
    (article44Paragraph1.expected .established .negated .established .negated .negated .negated).first = .negated ∧
    (article44Paragraph1.expected .established .negated .established .negated .negated .negated).third = .established ∧
    (article44Paragraph1.expected .established .established .established .negated .established .established).first = .negated ∧
    (article44Paragraph1.expected .established .established .established .negated .established .established).third = .established ∧
    (article44Paragraph1.expected .established .established .established .undetermined .established .established).first = .undetermined ∧
    (article44Paragraph1.expected .established .established .established .undetermined .established .established).third = .established ∧
    (article44Paragraph1.expected .established .negated .negated .established .negated .negated).first = .negated ∧
    (article44Paragraph1.expected .established .negated .negated .established .negated .negated).third = .established ∧
    (article44Paragraph1.expected .established .established .established .established .negated .established).first = .negated ∧
    (article44Paragraph1.expected .established .established .established .established .negated .established).third = .established ∧
    (article44Paragraph1.expected .established .established .established .established .undetermined .established).first = .undetermined ∧
    (article44Paragraph1.expected .established .established .established .established .undetermined .established).third = .established ∧
    (article44Paragraph1.expected .established .negated .negated .negated .established .negated).first = .negated ∧
    (article44Paragraph1.expected .established .negated .negated .negated .established .negated).third = .established ∧
    (article44Paragraph1.expected .established .established .established .established .established .negated).first = .negated ∧
    (article44Paragraph1.expected .established .established .established .established .established .negated).third = .established ∧
    (article44Paragraph1.expected .established .established .established .established .established .negated).fourth = .negated ∧
    (article44Paragraph1.expected .established .established .established .established .established .undetermined).first = .undetermined ∧
    (article44Paragraph1.expected .established .established .established .established .established .undetermined).third = .established ∧
    (article44Paragraph1.expected .established .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article44Paragraph1.expected .established .negated .negated .negated .negated .established).first = .negated ∧
    (article44Paragraph1.expected .established .negated .negated .negated .negated .established).third = .established ∧
    (article44Paragraph1.expected .established .negated .negated .negated .negated .established).fourth = .established ∧
    article44Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article44Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article44Paragraph1.expected .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article44Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article44Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article44Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article44Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article44Paragraph1_characterization (subject : FactStatus) (buildStreamlinedEfficientGrassrootsManagement : FactStatus) (scientificallySetTownshipInstitutions : FactStatus) (strengthenRuralCadreTraining : FactStatus) (improveRuralGrassrootsServiceSystem : FactStatus) (consolidateRuralGovernanceFoundation : FactStatus) :
    article44Paragraph1.expected subject buildStreamlinedEfficientGrassrootsManagement scientificallySetTownshipInstitutions strengthenRuralCadreTraining improveRuralGrassrootsServiceSystem consolidateRuralGovernanceFoundation = ⟨(((((subject.and buildStreamlinedEfficientGrassrootsManagement).and scientificallySetTownshipInstitutions).and strengthenRuralCadreTraining).and improveRuralGrassrootsServiceSystem).and consolidateRuralGovernanceFoundation), (subject.and buildStreamlinedEfficientGrassrootsManagement), (subject.and ((((buildStreamlinedEfficientGrassrootsManagement.or scientificallySetTownshipInstitutions).or strengthenRuralCadreTraining).or improveRuralGrassrootsServiceSystem).or consolidateRuralGovernanceFoundation)), (subject.and consolidateRuralGovernanceFoundation)⟩ :=
  rfl


@[legal_model] def article45Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationOrganizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 45, "1"⟩, "乡镇人民政府应当指导和支持农村基层群众性自治组织规范化、制度化建设，健全村民委员会民主决策机制和村务公开制度，增强村民自我管理、自我教育、自我服务、自我监督能力。"⟩
     methods := [.literal]
     conclusion := "乡镇人民政府应当指导和支持农村基层群众性自治组织规范化、制度化建设，健全村民委员会民主决策机制和村务公开制度，增强村民自我管理、自我教育、自我服务、自我监督能力。"
     scopeNote := "只核第45条第1款：第一项为乡镇人民政府与指导和支持农村基层群众性自治组织规范化、制度化建设、健全村民委员会民主决策机制、健全村务公开制度、增强村民自我管理、自我教育、自我服务、自我监督能力的合取，第二项为乡镇人民政府与指导和支持农村基层群众性自治组织规范化、制度化建设的合取，第三项为乡镇人民政府与4项任一的合取，第四项为乡镇人民政府与增强村民自我管理、自我教育、自我服务、自我监督能力的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为乡镇人民政府", "是否指导和支持农村基层群众性自治组织规范化、制度化建设", "是否健全村民委员会民主决策机制", "是否健全村务公开制度", "是否增强村民自我管理、自我教育、自我服务、自我监督能力"] },
   fun subject guideSupportSelfGovernanceOrganisationBuilding improveVillagersCommitteeDemocraticDecisionMechanism improveVillageAffairsDisclosureSystem enhanceVillagerSelfManagementEducationServiceSupervision => ⟨((((subject.and guideSupportSelfGovernanceOrganisationBuilding).and improveVillagersCommitteeDemocraticDecisionMechanism).and improveVillageAffairsDisclosureSystem).and enhanceVillagerSelfManagementEducationServiceSupervision), (subject.and guideSupportSelfGovernanceOrganisationBuilding), (subject.and (((guideSupportSelfGovernanceOrganisationBuilding.or improveVillagersCommitteeDemocraticDecisionMechanism).or improveVillageAffairsDisclosureSystem).or enhanceVillagerSelfManagementEducationServiceSupervision)), (subject.and enhanceVillagerSelfManagementEducationServiceSupervision)⟩⟩


theorem article45Paragraph1_established :
    article45Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article45Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article45Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article45Paragraph1_gates :
    (article45Paragraph1.expected .negated .established .established .established .established).first = .negated ∧
    (article45Paragraph1.expected .negated .established .established .established .established).third = .negated ∧
    (article45Paragraph1.expected .undetermined .established .established .established .established).first = .undetermined ∧
    (article45Paragraph1.expected .established .negated .established .established .established).first = .negated ∧
    (article45Paragraph1.expected .established .negated .established .established .established).third = .established ∧
    (article45Paragraph1.expected .established .negated .established .established .established).second = .negated ∧
    (article45Paragraph1.expected .established .undetermined .established .established .established).first = .undetermined ∧
    (article45Paragraph1.expected .established .undetermined .established .established .established).third = .established ∧
    (article45Paragraph1.expected .established .undetermined .established .established .established).second = .undetermined ∧
    (article45Paragraph1.expected .established .established .negated .negated .negated).first = .negated ∧
    (article45Paragraph1.expected .established .established .negated .negated .negated).third = .established ∧
    (article45Paragraph1.expected .established .established .negated .negated .negated).second = .established ∧
    (article45Paragraph1.expected .established .established .negated .established .established).first = .negated ∧
    (article45Paragraph1.expected .established .established .negated .established .established).third = .established ∧
    (article45Paragraph1.expected .established .established .undetermined .established .established).first = .undetermined ∧
    (article45Paragraph1.expected .established .established .undetermined .established .established).third = .established ∧
    (article45Paragraph1.expected .established .negated .established .negated .negated).first = .negated ∧
    (article45Paragraph1.expected .established .negated .established .negated .negated).third = .established ∧
    (article45Paragraph1.expected .established .established .established .negated .established).first = .negated ∧
    (article45Paragraph1.expected .established .established .established .negated .established).third = .established ∧
    (article45Paragraph1.expected .established .established .established .undetermined .established).first = .undetermined ∧
    (article45Paragraph1.expected .established .established .established .undetermined .established).third = .established ∧
    (article45Paragraph1.expected .established .negated .negated .established .negated).first = .negated ∧
    (article45Paragraph1.expected .established .negated .negated .established .negated).third = .established ∧
    (article45Paragraph1.expected .established .established .established .established .negated).first = .negated ∧
    (article45Paragraph1.expected .established .established .established .established .negated).third = .established ∧
    (article45Paragraph1.expected .established .established .established .established .negated).fourth = .negated ∧
    (article45Paragraph1.expected .established .established .established .established .undetermined).first = .undetermined ∧
    (article45Paragraph1.expected .established .established .established .established .undetermined).third = .established ∧
    (article45Paragraph1.expected .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article45Paragraph1.expected .established .negated .negated .negated .established).first = .negated ∧
    (article45Paragraph1.expected .established .negated .negated .negated .established).third = .established ∧
    (article45Paragraph1.expected .established .negated .negated .negated .established).fourth = .established ∧
    article45Paragraph1.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article45Paragraph1.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article45Paragraph1.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article45Paragraph1.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article45Paragraph1.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article45Paragraph1.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article45Paragraph1.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article45Paragraph1_characterization (subject : FactStatus) (guideSupportSelfGovernanceOrganisationBuilding : FactStatus) (improveVillagersCommitteeDemocraticDecisionMechanism : FactStatus) (improveVillageAffairsDisclosureSystem : FactStatus) (enhanceVillagerSelfManagementEducationServiceSupervision : FactStatus) :
    article45Paragraph1.expected subject guideSupportSelfGovernanceOrganisationBuilding improveVillagersCommitteeDemocraticDecisionMechanism improveVillageAffairsDisclosureSystem enhanceVillagerSelfManagementEducationServiceSupervision = ⟨((((subject.and guideSupportSelfGovernanceOrganisationBuilding).and improveVillagersCommitteeDemocraticDecisionMechanism).and improveVillageAffairsDisclosureSystem).and enhanceVillagerSelfManagementEducationServiceSupervision), (subject.and guideSupportSelfGovernanceOrganisationBuilding), (subject.and (((guideSupportSelfGovernanceOrganisationBuilding.or improveVillagersCommitteeDemocraticDecisionMechanism).or improveVillageAffairsDisclosureSystem).or enhanceVillagerSelfManagementEducationServiceSupervision)), (subject.and enhanceVillagerSelfManagementEducationServiceSupervision)⟩ :=
  rfl


@[legal_model] def article46Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationOrganizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 46, "1"⟩, "各级人民政府应当引导和支持农村集体经济组织发挥依法管理集体资产、合理开发集体资源、服务集体成员等方面的作用，保障农村集体经济组织的独立运营。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当引导和支持农村集体经济组织发挥依法管理集体资产、合理开发集体资源、服务集体成员等方面的作用，保障农村集体经济组织的独立运营。"
     scopeNote := "只核第46条第1款：第一项为各级人民政府与引导和支持农村集体经济组织发挥依法管理集体资产的作用、引导和支持农村集体经济组织发挥合理开发集体资源的作用、引导和支持农村集体经济组织发挥服务集体成员的作用、保障农村集体经济组织的独立运营的合取，第二项为各级人民政府与引导和支持农村集体经济组织发挥依法管理集体资产的作用的合取，第三项为各级人民政府与4项任一的合取，第四项为各级人民政府与保障农村集体经济组织的独立运营的合取；等方面列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否引导和支持农村集体经济组织发挥依法管理集体资产的作用", "是否引导和支持农村集体经济组织发挥合理开发集体资源的作用", "是否引导和支持农村集体经济组织发挥服务集体成员的作用", "是否保障农村集体经济组织的独立运营"] },
   fun subject guideCollectiveManageAssetsLawfully guideCollectiveDevelopResourcesReasonably guideCollectiveServeMembers safeguardCollectiveIndependentOperation => ⟨((((subject.and guideCollectiveManageAssetsLawfully).and guideCollectiveDevelopResourcesReasonably).and guideCollectiveServeMembers).and safeguardCollectiveIndependentOperation), (subject.and guideCollectiveManageAssetsLawfully), (subject.and (((guideCollectiveManageAssetsLawfully.or guideCollectiveDevelopResourcesReasonably).or guideCollectiveServeMembers).or safeguardCollectiveIndependentOperation)), (subject.and safeguardCollectiveIndependentOperation)⟩⟩


theorem article46Paragraph1_established :
    article46Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article46Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article46Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article46Paragraph1_gates :
    (article46Paragraph1.expected .negated .established .established .established .established).first = .negated ∧
    (article46Paragraph1.expected .negated .established .established .established .established).third = .negated ∧
    (article46Paragraph1.expected .undetermined .established .established .established .established).first = .undetermined ∧
    (article46Paragraph1.expected .established .negated .established .established .established).first = .negated ∧
    (article46Paragraph1.expected .established .negated .established .established .established).third = .established ∧
    (article46Paragraph1.expected .established .negated .established .established .established).second = .negated ∧
    (article46Paragraph1.expected .established .undetermined .established .established .established).first = .undetermined ∧
    (article46Paragraph1.expected .established .undetermined .established .established .established).third = .established ∧
    (article46Paragraph1.expected .established .undetermined .established .established .established).second = .undetermined ∧
    (article46Paragraph1.expected .established .established .negated .negated .negated).first = .negated ∧
    (article46Paragraph1.expected .established .established .negated .negated .negated).third = .established ∧
    (article46Paragraph1.expected .established .established .negated .negated .negated).second = .established ∧
    (article46Paragraph1.expected .established .established .negated .established .established).first = .negated ∧
    (article46Paragraph1.expected .established .established .negated .established .established).third = .established ∧
    (article46Paragraph1.expected .established .established .undetermined .established .established).first = .undetermined ∧
    (article46Paragraph1.expected .established .established .undetermined .established .established).third = .established ∧
    (article46Paragraph1.expected .established .negated .established .negated .negated).first = .negated ∧
    (article46Paragraph1.expected .established .negated .established .negated .negated).third = .established ∧
    (article46Paragraph1.expected .established .established .established .negated .established).first = .negated ∧
    (article46Paragraph1.expected .established .established .established .negated .established).third = .established ∧
    (article46Paragraph1.expected .established .established .established .undetermined .established).first = .undetermined ∧
    (article46Paragraph1.expected .established .established .established .undetermined .established).third = .established ∧
    (article46Paragraph1.expected .established .negated .negated .established .negated).first = .negated ∧
    (article46Paragraph1.expected .established .negated .negated .established .negated).third = .established ∧
    (article46Paragraph1.expected .established .established .established .established .negated).first = .negated ∧
    (article46Paragraph1.expected .established .established .established .established .negated).third = .established ∧
    (article46Paragraph1.expected .established .established .established .established .negated).fourth = .negated ∧
    (article46Paragraph1.expected .established .established .established .established .undetermined).first = .undetermined ∧
    (article46Paragraph1.expected .established .established .established .established .undetermined).third = .established ∧
    (article46Paragraph1.expected .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article46Paragraph1.expected .established .negated .negated .negated .established).first = .negated ∧
    (article46Paragraph1.expected .established .negated .negated .negated .established).third = .established ∧
    (article46Paragraph1.expected .established .negated .negated .negated .established).fourth = .established ∧
    article46Paragraph1.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article46Paragraph1.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article46Paragraph1.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article46Paragraph1.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article46Paragraph1.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article46Paragraph1.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article46Paragraph1.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article46Paragraph1_characterization (subject : FactStatus) (guideCollectiveManageAssetsLawfully : FactStatus) (guideCollectiveDevelopResourcesReasonably : FactStatus) (guideCollectiveServeMembers : FactStatus) (safeguardCollectiveIndependentOperation : FactStatus) :
    article46Paragraph1.expected subject guideCollectiveManageAssetsLawfully guideCollectiveDevelopResourcesReasonably guideCollectiveServeMembers safeguardCollectiveIndependentOperation = ⟨((((subject.and guideCollectiveManageAssetsLawfully).and guideCollectiveDevelopResourcesReasonably).and guideCollectiveServeMembers).and safeguardCollectiveIndependentOperation), (subject.and guideCollectiveManageAssetsLawfully), (subject.and (((guideCollectiveManageAssetsLawfully.or guideCollectiveDevelopResourcesReasonably).or guideCollectiveServeMembers).or safeguardCollectiveIndependentOperation)), (subject.and safeguardCollectiveIndependentOperation)⟩ :=
  rfl


@[legal_model] def article46Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationOrganizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 46, "2"⟩, "县级以上地方人民政府应当支持发展农民专业合作社、家庭农场、农业企业等多种经营主体，健全农业农村社会化服务体系。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府应当支持发展农民专业合作社、家庭农场、农业企业等多种经营主体，健全农业农村社会化服务体系。"
     scopeNote := "只核第46条第2款：第一项为县级以上地方人民政府与支持发展农民专业合作社、支持发展家庭农场、支持发展农业企业、健全农业农村社会化服务体系的合取，第二项为县级以上地方人民政府与支持发展农民专业合作社的合取，第三项为县级以上地方人民政府与4项任一的合取，第四项为县级以上地方人民政府与健全农业农村社会化服务体系的合取；等多种经营主体列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为县级以上地方人民政府", "是否支持发展农民专业合作社", "是否支持发展家庭农场", "是否支持发展农业企业", "是否健全农业农村社会化服务体系"] },
   fun subject supportFarmerProfessionalCooperatives supportFamilyFarms supportAgriculturalEnterprises improveAgriculturalRuralSocialisedServiceSystem => ⟨((((subject.and supportFarmerProfessionalCooperatives).and supportFamilyFarms).and supportAgriculturalEnterprises).and improveAgriculturalRuralSocialisedServiceSystem), (subject.and supportFarmerProfessionalCooperatives), (subject.and (((supportFarmerProfessionalCooperatives.or supportFamilyFarms).or supportAgriculturalEnterprises).or improveAgriculturalRuralSocialisedServiceSystem)), (subject.and improveAgriculturalRuralSocialisedServiceSystem)⟩⟩


theorem article46Paragraph2_established :
    article46Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article46Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article46Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article46Paragraph2_gates :
    (article46Paragraph2.expected .negated .established .established .established .established).first = .negated ∧
    (article46Paragraph2.expected .negated .established .established .established .established).third = .negated ∧
    (article46Paragraph2.expected .undetermined .established .established .established .established).first = .undetermined ∧
    (article46Paragraph2.expected .established .negated .established .established .established).first = .negated ∧
    (article46Paragraph2.expected .established .negated .established .established .established).third = .established ∧
    (article46Paragraph2.expected .established .negated .established .established .established).second = .negated ∧
    (article46Paragraph2.expected .established .undetermined .established .established .established).first = .undetermined ∧
    (article46Paragraph2.expected .established .undetermined .established .established .established).third = .established ∧
    (article46Paragraph2.expected .established .undetermined .established .established .established).second = .undetermined ∧
    (article46Paragraph2.expected .established .established .negated .negated .negated).first = .negated ∧
    (article46Paragraph2.expected .established .established .negated .negated .negated).third = .established ∧
    (article46Paragraph2.expected .established .established .negated .negated .negated).second = .established ∧
    (article46Paragraph2.expected .established .established .negated .established .established).first = .negated ∧
    (article46Paragraph2.expected .established .established .negated .established .established).third = .established ∧
    (article46Paragraph2.expected .established .established .undetermined .established .established).first = .undetermined ∧
    (article46Paragraph2.expected .established .established .undetermined .established .established).third = .established ∧
    (article46Paragraph2.expected .established .negated .established .negated .negated).first = .negated ∧
    (article46Paragraph2.expected .established .negated .established .negated .negated).third = .established ∧
    (article46Paragraph2.expected .established .established .established .negated .established).first = .negated ∧
    (article46Paragraph2.expected .established .established .established .negated .established).third = .established ∧
    (article46Paragraph2.expected .established .established .established .undetermined .established).first = .undetermined ∧
    (article46Paragraph2.expected .established .established .established .undetermined .established).third = .established ∧
    (article46Paragraph2.expected .established .negated .negated .established .negated).first = .negated ∧
    (article46Paragraph2.expected .established .negated .negated .established .negated).third = .established ∧
    (article46Paragraph2.expected .established .established .established .established .negated).first = .negated ∧
    (article46Paragraph2.expected .established .established .established .established .negated).third = .established ∧
    (article46Paragraph2.expected .established .established .established .established .negated).fourth = .negated ∧
    (article46Paragraph2.expected .established .established .established .established .undetermined).first = .undetermined ∧
    (article46Paragraph2.expected .established .established .established .established .undetermined).third = .established ∧
    (article46Paragraph2.expected .established .established .established .established .undetermined).fourth = .undetermined ∧
    (article46Paragraph2.expected .established .negated .negated .negated .established).first = .negated ∧
    (article46Paragraph2.expected .established .negated .negated .negated .established).third = .established ∧
    (article46Paragraph2.expected .established .negated .negated .negated .established).fourth = .established ∧
    article46Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article46Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article46Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article46Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article46Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article46Paragraph2.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article46Paragraph2.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article46Paragraph2_characterization (subject : FactStatus) (supportFarmerProfessionalCooperatives : FactStatus) (supportFamilyFarms : FactStatus) (supportAgriculturalEnterprises : FactStatus) (improveAgriculturalRuralSocialisedServiceSystem : FactStatus) :
    article46Paragraph2.expected subject supportFarmerProfessionalCooperatives supportFamilyFarms supportAgriculturalEnterprises improveAgriculturalRuralSocialisedServiceSystem = ⟨((((subject.and supportFarmerProfessionalCooperatives).and supportFamilyFarms).and supportAgriculturalEnterprises).and improveAgriculturalRuralSocialisedServiceSystem), (subject.and supportFarmerProfessionalCooperatives), (subject.and (((supportFarmerProfessionalCooperatives.or supportFamilyFarms).or supportAgriculturalEnterprises).or improveAgriculturalRuralSocialisedServiceSystem)), (subject.and improveAgriculturalRuralSocialisedServiceSystem)⟩ :=
  rfl


end CnLaw.Semantics.Economic.RuralRevitalization.Organization

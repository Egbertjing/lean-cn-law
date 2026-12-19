import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第24、25、26、27、28条 · 乡村人才工作、教育医疗人才、职业培训与人才流动激励

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰；开放
PR中第1、2、3、5、6、7、8、9条专题、第10、11、
12、13条专题、第15、16、17、18条专题与第19条
第2款、第20条、第21条第1、3款、第22、23条专题
不重叠，Issue中无乡村振兴促进法专题。本专题
接续第三章人才支撑第24至28条全部九款。第74条
施行条款按仓库统一效力事件机制处理，本专题
不另写本地日期比较，待共享效力事件登记覆盖
cn_05_060 后绑定，故不在本专题范围内。

本专题只核上述九款：第24条乡村人才工作体制
机制；第25条第1款农村教育与乡村教师、第2款
乡村医疗卫生队伍、第3款各类人才与文化人才；
第26条职业教育培训与高素质农民；第27条涉农
专业与农村专业人才；第28条第1款城市人才流动、
第2款人才激励机制与志愿服务平台、第3款农村
集体经济组织福利待遇。每项以主体类别为独立
入参门控，并列行为逐项独立入参；合取与析取
为强克莱尼语义，任一析取分支确立时析取即
确立，未定只在可能影响结果时传播、不塌陷为
否定、也不污染无关结论。等字列举不穷尽。
第28条第3款为可以提供：第二项为可提供
的许可触发（主体与根据实际情况），第四项为
实际提供，第一项为许可条件与实际提供均已
实施的合取；未实际提供不否定许可，也不编码
必然提供。结论字段依次为第一至第四项
职责或者触发状态；否定只表示本款该项未触发，
不表示其他条文无相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.TalentSupport
open CnLaw CnLaw.Organization

/-- 乡村人才工作、教育医疗人才、职业培训与人才流动激励结论：第一至第四项职责或者触发状态。 -/
@[legal_model] structure RuralRevitalizationTalentSupportOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article24Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 24, "1"⟩, "国家健全乡村人才工作体制机制，采取措施鼓励和支持社会各方面提供教育培训、技术支持、创业指导等服务，培养本土人才，引导城市人才下乡，推动专业人才服务乡村，促进农业农村人才队伍建设。"⟩
     methods := [.literal]
     conclusion := "国家健全乡村人才工作体制机制，采取措施鼓励和支持社会各方面提供教育培训、技术支持、创业指导等服务，培养本土人才，引导城市人才下乡，推动专业人才服务乡村，促进农业农村人才队伍建设。"
     scopeNote := "只核第24条第1款：第一项为国家与健全乡村人才工作体制机制、采取措施鼓励和支持社会各方面提供教育培训、技术支持、创业指导等服务、培养本土人才、引导城市人才下乡、推动专业人才服务乡村、促进农业农村人才队伍建设的合取，第二项为国家与健全乡村人才工作体制机制的合取，第三项为国家与6项任一的合取，第四项为国家与促进农业农村人才队伍建设的合取；等服务列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否健全乡村人才工作体制机制", "是否采取措施鼓励和支持社会各方面提供教育培训、技术支持、创业指导等服务", "是否培养本土人才", "是否引导城市人才下乡", "是否推动专业人才服务乡村", "是否促进农业农村人才队伍建设"] },
   fun subject improveTalentWorkMechanism encourageSocialServices cultivateLocalTalent guideUrbanTalentToCountryside promoteProfessionalTalentService promoteAgriculturalTalentTeam => ⟨((((((subject.and improveTalentWorkMechanism).and encourageSocialServices).and cultivateLocalTalent).and guideUrbanTalentToCountryside).and promoteProfessionalTalentService).and promoteAgriculturalTalentTeam), (subject.and improveTalentWorkMechanism), (subject.and (((((improveTalentWorkMechanism.or encourageSocialServices).or cultivateLocalTalent).or guideUrbanTalentToCountryside).or promoteProfessionalTalentService).or promoteAgriculturalTalentTeam)), (subject.and promoteAgriculturalTalentTeam)⟩⟩


theorem article24Paragraph1_established :
    article24Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article24Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article24Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article24Paragraph1_gates :
    (article24Paragraph1.expected .negated .established .established .established .established .established .established).first = .negated ∧ (article24Paragraph1.expected .negated .established .established .established .established .established .established).third = .negated ∧
    (article24Paragraph1.expected .undetermined .established .established .established .established .established .established).first = .undetermined ∧
    (article24Paragraph1.expected .established .negated .established .established .established .established .established).first = .negated ∧ (article24Paragraph1.expected .established .negated .established .established .established .established .established).third = .established ∧
    (article24Paragraph1.expected .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article24Paragraph1.expected .established .undetermined .established .established .established .established .established).third = .established ∧
    (article24Paragraph1.expected .established .established .negated .negated .negated .negated .negated).first = .negated ∧ (article24Paragraph1.expected .established .established .negated .negated .negated .negated .negated).third = .established ∧
    (article24Paragraph1.expected .established .established .negated .established .established .established .established).first = .negated ∧ (article24Paragraph1.expected .established .established .negated .established .established .established .established).third = .established ∧
    (article24Paragraph1.expected .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article24Paragraph1.expected .established .established .undetermined .established .established .established .established).third = .established ∧
    (article24Paragraph1.expected .established .negated .established .negated .negated .negated .negated).first = .negated ∧ (article24Paragraph1.expected .established .negated .established .negated .negated .negated .negated).third = .established ∧
    (article24Paragraph1.expected .established .established .established .negated .established .established .established).first = .negated ∧ (article24Paragraph1.expected .established .established .established .negated .established .established .established).third = .established ∧
    (article24Paragraph1.expected .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article24Paragraph1.expected .established .established .established .undetermined .established .established .established).third = .established ∧
    (article24Paragraph1.expected .established .negated .negated .established .negated .negated .negated).first = .negated ∧ (article24Paragraph1.expected .established .negated .negated .established .negated .negated .negated).third = .established ∧
    (article24Paragraph1.expected .established .established .established .established .negated .established .established).first = .negated ∧ (article24Paragraph1.expected .established .established .established .established .negated .established .established).third = .established ∧
    (article24Paragraph1.expected .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article24Paragraph1.expected .established .established .established .established .undetermined .established .established).third = .established ∧
    (article24Paragraph1.expected .established .negated .negated .negated .established .negated .negated).first = .negated ∧ (article24Paragraph1.expected .established .negated .negated .negated .established .negated .negated).third = .established ∧
    (article24Paragraph1.expected .established .established .established .established .established .negated .established).first = .negated ∧ (article24Paragraph1.expected .established .established .established .established .established .negated .established).third = .established ∧
    (article24Paragraph1.expected .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article24Paragraph1.expected .established .established .established .established .established .undetermined .established).third = .established ∧
    (article24Paragraph1.expected .established .negated .negated .negated .negated .established .negated).first = .negated ∧ (article24Paragraph1.expected .established .negated .negated .negated .negated .established .negated).third = .established ∧
    (article24Paragraph1.expected .established .established .established .established .established .established .negated).first = .negated ∧ (article24Paragraph1.expected .established .established .established .established .established .established .negated).third = .established ∧
    (article24Paragraph1.expected .established .established .established .established .established .established .undetermined).first = .undetermined ∧ (article24Paragraph1.expected .established .established .established .established .established .established .undetermined).third = .established ∧
    (article24Paragraph1.expected .established .negated .negated .negated .negated .negated .established).first = .negated ∧ (article24Paragraph1.expected .established .negated .negated .negated .negated .negated .established).third = .established ∧
    article24Paragraph1.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article24Paragraph1.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article24Paragraph1.expected .established .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article24Paragraph1.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article24Paragraph1.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article24Paragraph1.expected .established .established .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article24Paragraph1.expected .established .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article24Paragraph1_characterization (subject : FactStatus) (improveTalentWorkMechanism : FactStatus) (encourageSocialServices : FactStatus) (cultivateLocalTalent : FactStatus) (guideUrbanTalentToCountryside : FactStatus) (promoteProfessionalTalentService : FactStatus) (promoteAgriculturalTalentTeam : FactStatus) :
    article24Paragraph1.expected subject improveTalentWorkMechanism encourageSocialServices cultivateLocalTalent guideUrbanTalentToCountryside promoteProfessionalTalentService promoteAgriculturalTalentTeam = ⟨((((((subject.and improveTalentWorkMechanism).and encourageSocialServices).and cultivateLocalTalent).and guideUrbanTalentToCountryside).and promoteProfessionalTalentService).and promoteAgriculturalTalentTeam), (subject.and improveTalentWorkMechanism), (subject.and (((((improveTalentWorkMechanism.or encourageSocialServices).or cultivateLocalTalent).or guideUrbanTalentToCountryside).or promoteProfessionalTalentService).or promoteAgriculturalTalentTeam)), (subject.and promoteAgriculturalTalentTeam)⟩ :=
  rfl



@[legal_model] def article25Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 25, "1"⟩, "各级人民政府应当加强农村教育工作统筹，持续改善农村学校办学条件，支持开展网络远程教育，提高农村基础教育质量，加大乡村教师培养力度，采取公费师范教育等方式吸引高等学校毕业生到乡村任教，对长期在乡村任教的教师在职称评定等方面给予优待，保障和改善乡村教师待遇，提高乡村教师学历水平、整体素质和乡村教育现代化水平。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当加强农村教育工作统筹，持续改善农村学校办学条件，支持开展网络远程教育，提高农村基础教育质量，加大乡村教师培养力度，采取公费师范教育等方式吸引高等学校毕业生到乡村任教，对长期在乡村任教的教师在职称评定等方面给予优待，保障和改善乡村教师待遇，提高乡村教师学历水平、整体素质和乡村教育现代化水平。"
     scopeNote := "只核第25条第1款：第一项为各级人民政府与加强农村教育工作统筹、持续改善农村学校办学条件、支持开展网络远程教育、提高农村基础教育质量、加大乡村教师培养力度、采取公费师范教育等方式吸引高等学校毕业生到乡村任教、对长期在乡村任教的教师在职称评定等方面给予优待、保障和改善乡村教师待遇、提高乡村教师学历水平、整体素质和乡村教育现代化水平的合取，第二项为各级人民政府与加强农村教育工作统筹的合取，第三项为各级人民政府与9项任一的合取，第四项为各级人民政府与提高乡村教师学历水平、整体素质和乡村教育现代化水平的合取；等方式、等方面列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否加强农村教育工作统筹", "是否持续改善农村学校办学条件", "是否支持开展网络远程教育", "是否提高农村基础教育质量", "是否加大乡村教师培养力度", "是否采取公费师范教育等方式吸引高等学校毕业生到乡村任教", "是否对长期在乡村任教的教师在职称评定等方面给予优待", "是否保障和改善乡村教师待遇", "是否提高乡村教师学历水平、整体素质和乡村教育现代化水平"] },
   fun subject strengthenRuralEducationCoordination improveRuralSchoolConditions supportOnlineDistanceEducation improveRuralBasicEducationQuality strengthenRuralTeacherTraining attractGraduatesToTeach preferentialTreatmentLongTermTeachers safeguardRuralTeacherTreatment raiseTeacherQualificationAndModernisation => ⟨(((((((((subject.and strengthenRuralEducationCoordination).and improveRuralSchoolConditions).and supportOnlineDistanceEducation).and improveRuralBasicEducationQuality).and strengthenRuralTeacherTraining).and attractGraduatesToTeach).and preferentialTreatmentLongTermTeachers).and safeguardRuralTeacherTreatment).and raiseTeacherQualificationAndModernisation), (subject.and strengthenRuralEducationCoordination), (subject.and ((((((((strengthenRuralEducationCoordination.or improveRuralSchoolConditions).or supportOnlineDistanceEducation).or improveRuralBasicEducationQuality).or strengthenRuralTeacherTraining).or attractGraduatesToTeach).or preferentialTreatmentLongTermTeachers).or safeguardRuralTeacherTreatment).or raiseTeacherQualificationAndModernisation)), (subject.and raiseTeacherQualificationAndModernisation)⟩⟩


theorem article25Paragraph1_established :
    article25Paragraph1.expected .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article25Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article25Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article25Paragraph1_gates :
    (article25Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established).first = .negated ∧ (article25Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established).third = .negated ∧
    (article25Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article25Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established).first = .negated ∧ (article25Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established).first = .undetermined ∧ (article25Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article25Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established).first = .negated ∧ (article25Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .established .undetermined .established .established .established .established .established .established .established).first = .undetermined ∧ (article25Paragraph1.expected .established .established .undetermined .established .established .established .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .negated .established .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article25Paragraph1.expected .established .negated .established .negated .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .established .negated .established .established .established .established .established .established).first = .negated ∧ (article25Paragraph1.expected .established .established .established .negated .established .established .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .established .established .undetermined .established .established .established .established .established .established).first = .undetermined ∧ (article25Paragraph1.expected .established .established .established .undetermined .established .established .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .negated .negated .established .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article25Paragraph1.expected .established .negated .negated .established .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .negated .established .established .established .established .established).first = .negated ∧ (article25Paragraph1.expected .established .established .established .established .negated .established .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article25Paragraph1.expected .established .established .established .established .undetermined .established .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .negated .negated .negated .established .negated .negated .negated .negated .negated).first = .negated ∧ (article25Paragraph1.expected .established .negated .negated .negated .established .negated .negated .negated .negated .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .negated .established .established .established .established).first = .negated ∧ (article25Paragraph1.expected .established .established .established .established .established .negated .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article25Paragraph1.expected .established .established .established .established .established .undetermined .established .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .negated .negated .negated .negated .established .negated .negated .negated .negated).first = .negated ∧ (article25Paragraph1.expected .established .negated .negated .negated .negated .established .negated .negated .negated .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .established .negated .established .established .established).first = .negated ∧ (article25Paragraph1.expected .established .established .established .established .established .established .negated .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article25Paragraph1.expected .established .established .established .established .established .established .undetermined .established .established .established).third = .established ∧
    (article25Paragraph1.expected .established .negated .negated .negated .negated .negated .established .negated .negated .negated).first = .negated ∧ (article25Paragraph1.expected .established .negated .negated .negated .negated .negated .established .negated .negated .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .established .established .negated .established .established).first = .negated ∧ (article25Paragraph1.expected .established .established .established .established .established .established .established .negated .established .established).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article25Paragraph1.expected .established .established .established .established .established .established .established .undetermined .established .established).third = .established ∧
    (article25Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established .negated .negated).first = .negated ∧ (article25Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established .negated .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .established .established .established .negated .established).first = .negated ∧ (article25Paragraph1.expected .established .established .established .established .established .established .established .established .negated .established).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article25Paragraph1.expected .established .established .established .established .established .established .established .established .undetermined .established).third = .established ∧
    (article25Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .established .negated).first = .negated ∧ (article25Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .established .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated).first = .negated ∧ (article25Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated).third = .established ∧
    (article25Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined).first = .undetermined ∧ (article25Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined).third = .established ∧
    (article25Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established).first = .negated ∧ (article25Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established).third = .established ∧
    article25Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article25Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article25Paragraph1.expected .established .established .negated .established .established .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article25Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article25Paragraph1.expected .established .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article25Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article25Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide


theorem article25Paragraph1_characterization (subject : FactStatus) (strengthenRuralEducationCoordination : FactStatus) (improveRuralSchoolConditions : FactStatus) (supportOnlineDistanceEducation : FactStatus) (improveRuralBasicEducationQuality : FactStatus) (strengthenRuralTeacherTraining : FactStatus) (attractGraduatesToTeach : FactStatus) (preferentialTreatmentLongTermTeachers : FactStatus) (safeguardRuralTeacherTreatment : FactStatus) (raiseTeacherQualificationAndModernisation : FactStatus) :
    article25Paragraph1.expected subject strengthenRuralEducationCoordination improveRuralSchoolConditions supportOnlineDistanceEducation improveRuralBasicEducationQuality strengthenRuralTeacherTraining attractGraduatesToTeach preferentialTreatmentLongTermTeachers safeguardRuralTeacherTreatment raiseTeacherQualificationAndModernisation = ⟨(((((((((subject.and strengthenRuralEducationCoordination).and improveRuralSchoolConditions).and supportOnlineDistanceEducation).and improveRuralBasicEducationQuality).and strengthenRuralTeacherTraining).and attractGraduatesToTeach).and preferentialTreatmentLongTermTeachers).and safeguardRuralTeacherTreatment).and raiseTeacherQualificationAndModernisation), (subject.and strengthenRuralEducationCoordination), (subject.and ((((((((strengthenRuralEducationCoordination.or improveRuralSchoolConditions).or supportOnlineDistanceEducation).or improveRuralBasicEducationQuality).or strengthenRuralTeacherTraining).or attractGraduatesToTeach).or preferentialTreatmentLongTermTeachers).or safeguardRuralTeacherTreatment).or raiseTeacherQualificationAndModernisation)), (subject.and raiseTeacherQualificationAndModernisation)⟩ :=
  rfl



@[legal_model] def article25Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 25, "2"⟩, "各级人民政府应当采取措施加强乡村医疗卫生队伍建设，支持县乡村医疗卫生人员参加培训、进修，建立县乡村上下贯通的职业发展机制，对在乡村工作的医疗卫生人员实行优惠待遇，鼓励医学院校毕业生到乡村工作，支持医师到乡村医疗卫生机构执业、开办乡村诊所、普及医疗卫生知识，提高乡村医疗卫生服务能力。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当采取措施加强乡村医疗卫生队伍建设，支持县乡村医疗卫生人员参加培训、进修，建立县乡村上下贯通的职业发展机制，对在乡村工作的医疗卫生人员实行优惠待遇，鼓励医学院校毕业生到乡村工作，支持医师到乡村医疗卫生机构执业、开办乡村诊所、普及医疗卫生知识，提高乡村医疗卫生服务能力。"
     scopeNote := "只核第25条第2款：第一项为各级人民政府与采取措施加强乡村医疗卫生队伍建设、支持县乡村医疗卫生人员参加培训、进修、建立县乡村上下贯通的职业发展机制、对在乡村工作的医疗卫生人员实行优惠待遇、鼓励医学院校毕业生到乡村工作、支持医师到乡村医疗卫生机构执业、开办乡村诊所、普及医疗卫生知识、提高乡村医疗卫生服务能力的合取，第二项为各级人民政府与采取措施加强乡村医疗卫生队伍建设的合取，第三项为各级人民政府与7项任一的合取，第四项为各级人民政府与提高乡村医疗卫生服务能力的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否采取措施加强乡村医疗卫生队伍建设", "是否支持县乡村医疗卫生人员参加培训、进修", "是否建立县乡村上下贯通的职业发展机制", "是否对在乡村工作的医疗卫生人员实行优惠待遇", "是否鼓励医学院校毕业生到乡村工作", "是否支持医师到乡村医疗卫生机构执业、开办乡村诊所、普及医疗卫生知识", "是否提高乡村医疗卫生服务能力"] },
   fun subject strengthenRuralMedicalTeam supportMedicalPersonnelTraining buildCareerDevelopmentMechanism preferentialTreatmentMedicalPersonnel encourageMedicalGraduates supportPhysiciansInRuralAreas improveRuralMedicalServiceCapacity => ⟨(((((((subject.and strengthenRuralMedicalTeam).and supportMedicalPersonnelTraining).and buildCareerDevelopmentMechanism).and preferentialTreatmentMedicalPersonnel).and encourageMedicalGraduates).and supportPhysiciansInRuralAreas).and improveRuralMedicalServiceCapacity), (subject.and strengthenRuralMedicalTeam), (subject.and ((((((strengthenRuralMedicalTeam.or supportMedicalPersonnelTraining).or buildCareerDevelopmentMechanism).or preferentialTreatmentMedicalPersonnel).or encourageMedicalGraduates).or supportPhysiciansInRuralAreas).or improveRuralMedicalServiceCapacity)), (subject.and improveRuralMedicalServiceCapacity)⟩⟩


theorem article25Paragraph2_established :
    article25Paragraph2.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article25Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article25Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article25Paragraph2_gates :
    (article25Paragraph2.expected .negated .established .established .established .established .established .established .established).first = .negated ∧ (article25Paragraph2.expected .negated .established .established .established .established .established .established .established).third = .negated ∧
    (article25Paragraph2.expected .undetermined .established .established .established .established .established .established .established).first = .undetermined ∧
    (article25Paragraph2.expected .established .negated .established .established .established .established .established .established).first = .negated ∧ (article25Paragraph2.expected .established .negated .established .established .established .established .established .established).third = .established ∧
    (article25Paragraph2.expected .established .undetermined .established .established .established .established .established .established).first = .undetermined ∧ (article25Paragraph2.expected .established .undetermined .established .established .established .established .established .established).third = .established ∧
    (article25Paragraph2.expected .established .established .negated .negated .negated .negated .negated .negated).first = .negated ∧ (article25Paragraph2.expected .established .established .negated .negated .negated .negated .negated .negated).third = .established ∧
    (article25Paragraph2.expected .established .established .negated .established .established .established .established .established).first = .negated ∧ (article25Paragraph2.expected .established .established .negated .established .established .established .established .established).third = .established ∧
    (article25Paragraph2.expected .established .established .undetermined .established .established .established .established .established).first = .undetermined ∧ (article25Paragraph2.expected .established .established .undetermined .established .established .established .established .established).third = .established ∧
    (article25Paragraph2.expected .established .negated .established .negated .negated .negated .negated .negated).first = .negated ∧ (article25Paragraph2.expected .established .negated .established .negated .negated .negated .negated .negated).third = .established ∧
    (article25Paragraph2.expected .established .established .established .negated .established .established .established .established).first = .negated ∧ (article25Paragraph2.expected .established .established .established .negated .established .established .established .established).third = .established ∧
    (article25Paragraph2.expected .established .established .established .undetermined .established .established .established .established).first = .undetermined ∧ (article25Paragraph2.expected .established .established .established .undetermined .established .established .established .established).third = .established ∧
    (article25Paragraph2.expected .established .negated .negated .established .negated .negated .negated .negated).first = .negated ∧ (article25Paragraph2.expected .established .negated .negated .established .negated .negated .negated .negated).third = .established ∧
    (article25Paragraph2.expected .established .established .established .established .negated .established .established .established).first = .negated ∧ (article25Paragraph2.expected .established .established .established .established .negated .established .established .established).third = .established ∧
    (article25Paragraph2.expected .established .established .established .established .undetermined .established .established .established).first = .undetermined ∧ (article25Paragraph2.expected .established .established .established .established .undetermined .established .established .established).third = .established ∧
    (article25Paragraph2.expected .established .negated .negated .negated .established .negated .negated .negated).first = .negated ∧ (article25Paragraph2.expected .established .negated .negated .negated .established .negated .negated .negated).third = .established ∧
    (article25Paragraph2.expected .established .established .established .established .established .negated .established .established).first = .negated ∧ (article25Paragraph2.expected .established .established .established .established .established .negated .established .established).third = .established ∧
    (article25Paragraph2.expected .established .established .established .established .established .undetermined .established .established).first = .undetermined ∧ (article25Paragraph2.expected .established .established .established .established .established .undetermined .established .established).third = .established ∧
    (article25Paragraph2.expected .established .negated .negated .negated .negated .established .negated .negated).first = .negated ∧ (article25Paragraph2.expected .established .negated .negated .negated .negated .established .negated .negated).third = .established ∧
    (article25Paragraph2.expected .established .established .established .established .established .established .negated .established).first = .negated ∧ (article25Paragraph2.expected .established .established .established .established .established .established .negated .established).third = .established ∧
    (article25Paragraph2.expected .established .established .established .established .established .established .undetermined .established).first = .undetermined ∧ (article25Paragraph2.expected .established .established .established .established .established .established .undetermined .established).third = .established ∧
    (article25Paragraph2.expected .established .negated .negated .negated .negated .negated .established .negated).first = .negated ∧ (article25Paragraph2.expected .established .negated .negated .negated .negated .negated .established .negated).third = .established ∧
    (article25Paragraph2.expected .established .established .established .established .established .established .established .negated).first = .negated ∧ (article25Paragraph2.expected .established .established .established .established .established .established .established .negated).third = .established ∧
    (article25Paragraph2.expected .established .established .established .established .established .established .established .undetermined).first = .undetermined ∧ (article25Paragraph2.expected .established .established .established .established .established .established .established .undetermined).third = .established ∧
    (article25Paragraph2.expected .established .negated .negated .negated .negated .negated .negated .established).first = .negated ∧ (article25Paragraph2.expected .established .negated .negated .negated .negated .negated .negated .established).third = .established ∧
    article25Paragraph2.expected .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article25Paragraph2.expected .undetermined .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article25Paragraph2.expected .established .established .negated .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article25Paragraph2.expected .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article25Paragraph2.expected .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article25Paragraph2.expected .established .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article25Paragraph2.expected .established .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article25Paragraph2_characterization (subject : FactStatus) (strengthenRuralMedicalTeam : FactStatus) (supportMedicalPersonnelTraining : FactStatus) (buildCareerDevelopmentMechanism : FactStatus) (preferentialTreatmentMedicalPersonnel : FactStatus) (encourageMedicalGraduates : FactStatus) (supportPhysiciansInRuralAreas : FactStatus) (improveRuralMedicalServiceCapacity : FactStatus) :
    article25Paragraph2.expected subject strengthenRuralMedicalTeam supportMedicalPersonnelTraining buildCareerDevelopmentMechanism preferentialTreatmentMedicalPersonnel encourageMedicalGraduates supportPhysiciansInRuralAreas improveRuralMedicalServiceCapacity = ⟨(((((((subject.and strengthenRuralMedicalTeam).and supportMedicalPersonnelTraining).and buildCareerDevelopmentMechanism).and preferentialTreatmentMedicalPersonnel).and encourageMedicalGraduates).and supportPhysiciansInRuralAreas).and improveRuralMedicalServiceCapacity), (subject.and strengthenRuralMedicalTeam), (subject.and ((((((strengthenRuralMedicalTeam.or supportMedicalPersonnelTraining).or buildCareerDevelopmentMechanism).or preferentialTreatmentMedicalPersonnel).or encourageMedicalGraduates).or supportPhysiciansInRuralAreas).or improveRuralMedicalServiceCapacity)), (subject.and improveRuralMedicalServiceCapacity)⟩ :=
  rfl



@[legal_model] def article25Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 25, "3"⟩, "各级人民政府应当采取措施培育农业科技人才、经营管理人才、法律服务人才、社会工作人才，加强乡村文化人才队伍建设，培育乡村文化骨干力量。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当采取措施培育农业科技人才、经营管理人才、法律服务人才、社会工作人才，加强乡村文化人才队伍建设，培育乡村文化骨干力量。"
     scopeNote := "只核第25条第3款：第一项为各级人民政府与采取措施培育农业科技人才、经营管理人才、法律服务人才、社会工作人才、加强乡村文化人才队伍建设、培育乡村文化骨干力量的合取，第二项为各级人民政府与采取措施培育农业科技人才、经营管理人才、法律服务人才、社会工作人才的合取，第三项为各级人民政府与3项任一的合取，第四项为各级人民政府与培育乡村文化骨干力量的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否采取措施培育农业科技人才、经营管理人才、法律服务人才、社会工作人才", "是否加强乡村文化人才队伍建设", "是否培育乡村文化骨干力量"] },
   fun subject cultivateVariousTalent strengthenRuralCulturalTalentTeam cultivateCulturalBackbone => ⟨(((subject.and cultivateVariousTalent).and strengthenRuralCulturalTalentTeam).and cultivateCulturalBackbone), (subject.and cultivateVariousTalent), (subject.and ((cultivateVariousTalent.or strengthenRuralCulturalTalentTeam).or cultivateCulturalBackbone)), (subject.and cultivateCulturalBackbone)⟩⟩


theorem article25Paragraph3_established :
    article25Paragraph3.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article25Paragraph3.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article25Paragraph3.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article25Paragraph3_gates :
    (article25Paragraph3.expected .negated .established .established .established).first = .negated ∧ (article25Paragraph3.expected .negated .established .established .established).third = .negated ∧
    (article25Paragraph3.expected .undetermined .established .established .established).first = .undetermined ∧
    (article25Paragraph3.expected .established .negated .established .established).first = .negated ∧ (article25Paragraph3.expected .established .negated .established .established).third = .established ∧
    (article25Paragraph3.expected .established .undetermined .established .established).first = .undetermined ∧ (article25Paragraph3.expected .established .undetermined .established .established).third = .established ∧
    (article25Paragraph3.expected .established .established .negated .negated).first = .negated ∧ (article25Paragraph3.expected .established .established .negated .negated).third = .established ∧
    (article25Paragraph3.expected .established .established .negated .established).first = .negated ∧ (article25Paragraph3.expected .established .established .negated .established).third = .established ∧
    (article25Paragraph3.expected .established .established .undetermined .established).first = .undetermined ∧ (article25Paragraph3.expected .established .established .undetermined .established).third = .established ∧
    (article25Paragraph3.expected .established .negated .established .negated).first = .negated ∧ (article25Paragraph3.expected .established .negated .established .negated).third = .established ∧
    (article25Paragraph3.expected .established .established .established .negated).first = .negated ∧ (article25Paragraph3.expected .established .established .established .negated).third = .established ∧
    (article25Paragraph3.expected .established .established .established .undetermined).first = .undetermined ∧ (article25Paragraph3.expected .established .established .established .undetermined).third = .established ∧
    (article25Paragraph3.expected .established .negated .negated .established).first = .negated ∧ (article25Paragraph3.expected .established .negated .negated .established).third = .established ∧
    article25Paragraph3.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article25Paragraph3.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article25Paragraph3.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article25Paragraph3.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article25Paragraph3.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article25Paragraph3.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article25Paragraph3.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article25Paragraph3_characterization (subject : FactStatus) (cultivateVariousTalent : FactStatus) (strengthenRuralCulturalTalentTeam : FactStatus) (cultivateCulturalBackbone : FactStatus) :
    article25Paragraph3.expected subject cultivateVariousTalent strengthenRuralCulturalTalentTeam cultivateCulturalBackbone = ⟨(((subject.and cultivateVariousTalent).and strengthenRuralCulturalTalentTeam).and cultivateCulturalBackbone), (subject.and cultivateVariousTalent), (subject.and ((cultivateVariousTalent.or strengthenRuralCulturalTalentTeam).or cultivateCulturalBackbone)), (subject.and cultivateCulturalBackbone)⟩ :=
  rfl



@[legal_model] def article26Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 26, "1"⟩, "各级人民政府应当采取措施，加强职业教育和继续教育，组织开展农业技能培训、返乡创业就业培训和职业技能培训，培养有文化、懂技术、善经营、会管理的高素质农民和农村实用人才、创新创业带头人。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当采取措施，加强职业教育和继续教育，组织开展农业技能培训、返乡创业就业培训和职业技能培训，培养有文化、懂技术、善经营、会管理的高素质农民和农村实用人才、创新创业带头人。"
     scopeNote := "只核第26条第1款：第一项为各级人民政府与采取措施加强职业教育和继续教育、组织开展农业技能培训、返乡创业就业培训和职业技能培训、培养有文化、懂技术、善经营、会管理的高素质农民和农村实用人才、创新创业带头人的合取，第二项为各级人民政府与采取措施加强职业教育和继续教育的合取，第三项为各级人民政府与3项任一的合取，第四项为各级人民政府与培养有文化、懂技术、善经营、会管理的高素质农民和农村实用人才、创新创业带头人的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否采取措施加强职业教育和继续教育", "是否组织开展农业技能培训、返乡创业就业培训和职业技能培训", "是否培养有文化、懂技术、善经营、会管理的高素质农民和农村实用人才、创新创业带头人"] },
   fun subject strengthenVocationalAndContinuingEducation organiseSkillsTraining cultivateHighQualityFarmers => ⟨(((subject.and strengthenVocationalAndContinuingEducation).and organiseSkillsTraining).and cultivateHighQualityFarmers), (subject.and strengthenVocationalAndContinuingEducation), (subject.and ((strengthenVocationalAndContinuingEducation.or organiseSkillsTraining).or cultivateHighQualityFarmers)), (subject.and cultivateHighQualityFarmers)⟩⟩


theorem article26Paragraph1_established :
    article26Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article26Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article26Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article26Paragraph1_gates :
    (article26Paragraph1.expected .negated .established .established .established).first = .negated ∧ (article26Paragraph1.expected .negated .established .established .established).third = .negated ∧
    (article26Paragraph1.expected .undetermined .established .established .established).first = .undetermined ∧
    (article26Paragraph1.expected .established .negated .established .established).first = .negated ∧ (article26Paragraph1.expected .established .negated .established .established).third = .established ∧
    (article26Paragraph1.expected .established .undetermined .established .established).first = .undetermined ∧ (article26Paragraph1.expected .established .undetermined .established .established).third = .established ∧
    (article26Paragraph1.expected .established .established .negated .negated).first = .negated ∧ (article26Paragraph1.expected .established .established .negated .negated).third = .established ∧
    (article26Paragraph1.expected .established .established .negated .established).first = .negated ∧ (article26Paragraph1.expected .established .established .negated .established).third = .established ∧
    (article26Paragraph1.expected .established .established .undetermined .established).first = .undetermined ∧ (article26Paragraph1.expected .established .established .undetermined .established).third = .established ∧
    (article26Paragraph1.expected .established .negated .established .negated).first = .negated ∧ (article26Paragraph1.expected .established .negated .established .negated).third = .established ∧
    (article26Paragraph1.expected .established .established .established .negated).first = .negated ∧ (article26Paragraph1.expected .established .established .established .negated).third = .established ∧
    (article26Paragraph1.expected .established .established .established .undetermined).first = .undetermined ∧ (article26Paragraph1.expected .established .established .established .undetermined).third = .established ∧
    (article26Paragraph1.expected .established .negated .negated .established).first = .negated ∧ (article26Paragraph1.expected .established .negated .negated .established).third = .established ∧
    article26Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article26Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article26Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article26Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article26Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article26Paragraph1.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article26Paragraph1.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article26Paragraph1_characterization (subject : FactStatus) (strengthenVocationalAndContinuingEducation : FactStatus) (organiseSkillsTraining : FactStatus) (cultivateHighQualityFarmers : FactStatus) :
    article26Paragraph1.expected subject strengthenVocationalAndContinuingEducation organiseSkillsTraining cultivateHighQualityFarmers = ⟨(((subject.and strengthenVocationalAndContinuingEducation).and organiseSkillsTraining).and cultivateHighQualityFarmers), (subject.and strengthenVocationalAndContinuingEducation), (subject.and ((strengthenVocationalAndContinuingEducation.or organiseSkillsTraining).or cultivateHighQualityFarmers)), (subject.and cultivateHighQualityFarmers)⟩ :=
  rfl



@[legal_model] def article27Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 27, "1"⟩, "县级以上人民政府及其教育行政部门应当指导、支持高等学校、职业学校设置涉农相关专业，加大农村专业人才培养力度，鼓励高等学校、职业学校毕业生到农村就业创业。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府及其教育行政部门应当指导、支持高等学校、职业学校设置涉农相关专业，加大农村专业人才培养力度，鼓励高等学校、职业学校毕业生到农村就业创业。"
     scopeNote := "只核第27条第1款：第一项为县级以上人民政府及其教育行政部门与指导、支持高等学校、职业学校设置涉农相关专业、加大农村专业人才培养力度、鼓励高等学校、职业学校毕业生到农村就业创业的合取，第二项为县级以上人民政府及其教育行政部门与指导、支持高等学校、职业学校设置涉农相关专业的合取，第三项为县级以上人民政府及其教育行政部门与3项任一的合取，第四项为县级以上人民政府及其教育行政部门与鼓励高等学校、职业学校毕业生到农村就业创业的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为县级以上人民政府及其教育行政部门", "是否指导、支持高等学校、职业学校设置涉农相关专业", "是否加大农村专业人才培养力度", "是否鼓励高等学校、职业学校毕业生到农村就业创业"] },
   fun subject guideAgricultureRelatedMajors strengthenRuralProfessionalTalentTraining encourageGraduatesRuralEmployment => ⟨(((subject.and guideAgricultureRelatedMajors).and strengthenRuralProfessionalTalentTraining).and encourageGraduatesRuralEmployment), (subject.and guideAgricultureRelatedMajors), (subject.and ((guideAgricultureRelatedMajors.or strengthenRuralProfessionalTalentTraining).or encourageGraduatesRuralEmployment)), (subject.and encourageGraduatesRuralEmployment)⟩⟩


theorem article27Paragraph1_established :
    article27Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article27Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article27Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article27Paragraph1_gates :
    (article27Paragraph1.expected .negated .established .established .established).first = .negated ∧ (article27Paragraph1.expected .negated .established .established .established).third = .negated ∧
    (article27Paragraph1.expected .undetermined .established .established .established).first = .undetermined ∧
    (article27Paragraph1.expected .established .negated .established .established).first = .negated ∧ (article27Paragraph1.expected .established .negated .established .established).third = .established ∧
    (article27Paragraph1.expected .established .undetermined .established .established).first = .undetermined ∧ (article27Paragraph1.expected .established .undetermined .established .established).third = .established ∧
    (article27Paragraph1.expected .established .established .negated .negated).first = .negated ∧ (article27Paragraph1.expected .established .established .negated .negated).third = .established ∧
    (article27Paragraph1.expected .established .established .negated .established).first = .negated ∧ (article27Paragraph1.expected .established .established .negated .established).third = .established ∧
    (article27Paragraph1.expected .established .established .undetermined .established).first = .undetermined ∧ (article27Paragraph1.expected .established .established .undetermined .established).third = .established ∧
    (article27Paragraph1.expected .established .negated .established .negated).first = .negated ∧ (article27Paragraph1.expected .established .negated .established .negated).third = .established ∧
    (article27Paragraph1.expected .established .established .established .negated).first = .negated ∧ (article27Paragraph1.expected .established .established .established .negated).third = .established ∧
    (article27Paragraph1.expected .established .established .established .undetermined).first = .undetermined ∧ (article27Paragraph1.expected .established .established .established .undetermined).third = .established ∧
    (article27Paragraph1.expected .established .negated .negated .established).first = .negated ∧ (article27Paragraph1.expected .established .negated .negated .established).third = .established ∧
    article27Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article27Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article27Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article27Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article27Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article27Paragraph1.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article27Paragraph1.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article27Paragraph1_characterization (subject : FactStatus) (guideAgricultureRelatedMajors : FactStatus) (strengthenRuralProfessionalTalentTraining : FactStatus) (encourageGraduatesRuralEmployment : FactStatus) :
    article27Paragraph1.expected subject guideAgricultureRelatedMajors strengthenRuralProfessionalTalentTraining encourageGraduatesRuralEmployment = ⟨(((subject.and guideAgricultureRelatedMajors).and strengthenRuralProfessionalTalentTraining).and encourageGraduatesRuralEmployment), (subject.and guideAgricultureRelatedMajors), (subject.and ((guideAgricultureRelatedMajors.or strengthenRuralProfessionalTalentTraining).or encourageGraduatesRuralEmployment)), (subject.and encourageGraduatesRuralEmployment)⟩ :=
  rfl



@[legal_model] def article28Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 28, "1"⟩, "国家鼓励城市人才向乡村流动，建立健全城乡、区域、校地之间人才培养合作与交流机制。"⟩
     methods := [.literal]
     conclusion := "国家鼓励城市人才向乡村流动，建立健全城乡、区域、校地之间人才培养合作与交流机制。"
     scopeNote := "只核第28条第1款：第一项为国家与鼓励城市人才向乡村流动、建立健全城乡、区域、校地之间人才培养合作与交流机制的合取，第二项为国家与鼓励城市人才向乡村流动的合取，第三项为国家与2项任一的合取，第四项为国家与建立健全城乡、区域、校地之间人才培养合作与交流机制的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否鼓励城市人才向乡村流动", "是否建立健全城乡、区域、校地之间人才培养合作与交流机制"] },
   fun subject encourageUrbanTalentFlow buildTalentCooperationMechanism => ⟨((subject.and encourageUrbanTalentFlow).and buildTalentCooperationMechanism), (subject.and encourageUrbanTalentFlow), (subject.and (encourageUrbanTalentFlow.or buildTalentCooperationMechanism)), (subject.and buildTalentCooperationMechanism)⟩⟩


theorem article28Paragraph1_established :
    article28Paragraph1.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article28Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article28Paragraph1_gates :
    (article28Paragraph1.expected .negated .established .established).first = .negated ∧ (article28Paragraph1.expected .negated .established .established).third = .negated ∧
    (article28Paragraph1.expected .undetermined .established .established).first = .undetermined ∧
    (article28Paragraph1.expected .established .negated .established).first = .negated ∧ (article28Paragraph1.expected .established .negated .established).third = .established ∧
    (article28Paragraph1.expected .established .undetermined .established).first = .undetermined ∧ (article28Paragraph1.expected .established .undetermined .established).third = .established ∧
    (article28Paragraph1.expected .established .established .negated).first = .negated ∧ (article28Paragraph1.expected .established .established .negated).third = .established ∧
    (article28Paragraph1.expected .established .established .negated).first = .negated ∧ (article28Paragraph1.expected .established .established .negated).third = .established ∧
    (article28Paragraph1.expected .established .established .undetermined).first = .undetermined ∧ (article28Paragraph1.expected .established .established .undetermined).third = .established ∧
    (article28Paragraph1.expected .established .negated .established).first = .negated ∧ (article28Paragraph1.expected .established .negated .established).third = .established ∧
    article28Paragraph1.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article28Paragraph1.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph1.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph1.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph1.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article28Paragraph1.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph1.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article28Paragraph1_characterization (subject : FactStatus) (encourageUrbanTalentFlow : FactStatus) (buildTalentCooperationMechanism : FactStatus) :
    article28Paragraph1.expected subject encourageUrbanTalentFlow buildTalentCooperationMechanism = ⟨((subject.and encourageUrbanTalentFlow).and buildTalentCooperationMechanism), (subject.and encourageUrbanTalentFlow), (subject.and (encourageUrbanTalentFlow.or buildTalentCooperationMechanism)), (subject.and buildTalentCooperationMechanism)⟩ :=
  rfl



@[legal_model] def article28Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 28, "2"⟩, "县级以上人民政府应当建立鼓励各类人才参与乡村建设的激励机制，搭建社会工作和乡村建设志愿服务平台，支持和引导各类人才通过多种方式服务乡村振兴。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府应当建立鼓励各类人才参与乡村建设的激励机制，搭建社会工作和乡村建设志愿服务平台，支持和引导各类人才通过多种方式服务乡村振兴。"
     scopeNote := "只核第28条第2款：第一项为县级以上人民政府与建立鼓励各类人才参与乡村建设的激励机制、搭建社会工作和乡村建设志愿服务平台、支持和引导各类人才通过多种方式服务乡村振兴的合取，第二项为县级以上人民政府与建立鼓励各类人才参与乡村建设的激励机制的合取，第三项为县级以上人民政府与3项任一的合取，第四项为县级以上人民政府与支持和引导各类人才通过多种方式服务乡村振兴的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为县级以上人民政府", "是否建立鼓励各类人才参与乡村建设的激励机制", "是否搭建社会工作和乡村建设志愿服务平台", "是否支持和引导各类人才通过多种方式服务乡村振兴"] },
   fun subject buildTalentIncentiveMechanism buildVolunteerServicePlatform supportTalentServingRevitalization => ⟨(((subject.and buildTalentIncentiveMechanism).and buildVolunteerServicePlatform).and supportTalentServingRevitalization), (subject.and buildTalentIncentiveMechanism), (subject.and ((buildTalentIncentiveMechanism.or buildVolunteerServicePlatform).or supportTalentServingRevitalization)), (subject.and supportTalentServingRevitalization)⟩⟩


theorem article28Paragraph2_established :
    article28Paragraph2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article28Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article28Paragraph2_gates :
    (article28Paragraph2.expected .negated .established .established .established).first = .negated ∧ (article28Paragraph2.expected .negated .established .established .established).third = .negated ∧
    (article28Paragraph2.expected .undetermined .established .established .established).first = .undetermined ∧
    (article28Paragraph2.expected .established .negated .established .established).first = .negated ∧ (article28Paragraph2.expected .established .negated .established .established).third = .established ∧
    (article28Paragraph2.expected .established .undetermined .established .established).first = .undetermined ∧ (article28Paragraph2.expected .established .undetermined .established .established).third = .established ∧
    (article28Paragraph2.expected .established .established .negated .negated).first = .negated ∧ (article28Paragraph2.expected .established .established .negated .negated).third = .established ∧
    (article28Paragraph2.expected .established .established .negated .established).first = .negated ∧ (article28Paragraph2.expected .established .established .negated .established).third = .established ∧
    (article28Paragraph2.expected .established .established .undetermined .established).first = .undetermined ∧ (article28Paragraph2.expected .established .established .undetermined .established).third = .established ∧
    (article28Paragraph2.expected .established .negated .established .negated).first = .negated ∧ (article28Paragraph2.expected .established .negated .established .negated).third = .established ∧
    (article28Paragraph2.expected .established .established .established .negated).first = .negated ∧ (article28Paragraph2.expected .established .established .established .negated).third = .established ∧
    (article28Paragraph2.expected .established .established .established .undetermined).first = .undetermined ∧ (article28Paragraph2.expected .established .established .established .undetermined).third = .established ∧
    (article28Paragraph2.expected .established .negated .negated .established).first = .negated ∧ (article28Paragraph2.expected .established .negated .negated .established).third = .established ∧
    article28Paragraph2.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article28Paragraph2.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph2.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article28Paragraph2.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph2.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article28Paragraph2.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph2.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article28Paragraph2_characterization (subject : FactStatus) (buildTalentIncentiveMechanism : FactStatus) (buildVolunteerServicePlatform : FactStatus) (supportTalentServingRevitalization : FactStatus) :
    article28Paragraph2.expected subject buildTalentIncentiveMechanism buildVolunteerServicePlatform supportTalentServingRevitalization = ⟨(((subject.and buildTalentIncentiveMechanism).and buildVolunteerServicePlatform).and supportTalentServingRevitalization), (subject.and buildTalentIncentiveMechanism), (subject.and ((buildTalentIncentiveMechanism.or buildVolunteerServicePlatform).or supportTalentServingRevitalization)), (subject.and supportTalentServingRevitalization)⟩ :=
  rfl



@[legal_model] def article28Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationTalentSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 28, "3"⟩, "农村集体经济组织可以根据实际情况提供相关的福利待遇。"⟩
     methods := [.literal]
     conclusion := "农村集体经济组织可以根据实际情况提供相关的福利待遇。"
     scopeNote := "只核第28条第3款：第一项为农村集体经济组织与根据实际情况、提供相关的福利待遇的合取，第二项为农村集体经济组织与根据实际情况的合取，第三项为农村集体经济组织与2项任一的合取，第四项为农村集体经济组织与提供相关的福利待遇的合取；本款为可以提供：第二项为可提供相关福利待遇的许可触发（农村集体经济组织与根据实际情况），第四项为实际提供相关福利待遇，第一项为许可条件与实际提供均已实施的合取，未实际提供不否定许可、不编码必然提供；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为农村集体经济组织", "是否根据实际情况", "是否提供相关的福利待遇"] },
   fun subject accordingToActualCircumstances provideRelevantWelfare => ⟨((subject.and accordingToActualCircumstances).and provideRelevantWelfare), (subject.and accordingToActualCircumstances), (subject.and (accordingToActualCircumstances.or provideRelevantWelfare)), (subject.and provideRelevantWelfare)⟩⟩


theorem article28Paragraph3_established :
    article28Paragraph3.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article28Paragraph3.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph3.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide


theorem article28Paragraph3_gates :
    (article28Paragraph3.expected .negated .established .established).first = .negated ∧ (article28Paragraph3.expected .negated .established .established).third = .negated ∧
    (article28Paragraph3.expected .undetermined .established .established).first = .undetermined ∧
    (article28Paragraph3.expected .established .negated .established).first = .negated ∧ (article28Paragraph3.expected .established .negated .established).third = .established ∧
    (article28Paragraph3.expected .established .undetermined .established).first = .undetermined ∧ (article28Paragraph3.expected .established .undetermined .established).third = .established ∧
    (article28Paragraph3.expected .established .established .negated).first = .negated ∧ (article28Paragraph3.expected .established .established .negated).third = .established ∧
    (article28Paragraph3.expected .established .established .negated).first = .negated ∧ (article28Paragraph3.expected .established .established .negated).third = .established ∧
    (article28Paragraph3.expected .established .established .undetermined).first = .undetermined ∧ (article28Paragraph3.expected .established .established .undetermined).third = .established ∧
    (article28Paragraph3.expected .established .negated .established).first = .negated ∧ (article28Paragraph3.expected .established .negated .established).third = .established ∧
    article28Paragraph3.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article28Paragraph3.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph3.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph3.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph3.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article28Paragraph3.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph3.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide


theorem article28Paragraph3_characterization (subject : FactStatus) (accordingToActualCircumstances : FactStatus) (provideRelevantWelfare : FactStatus) :
    article28Paragraph3.expected subject accordingToActualCircumstances provideRelevantWelfare = ⟨((subject.and accordingToActualCircumstances).and provideRelevantWelfare), (subject.and accordingToActualCircumstances), (subject.and (accordingToActualCircumstances.or provideRelevantWelfare)), (subject.and provideRelevantWelfare)⟩ :=
  rfl



end CnLaw.Semantics.Economic.RuralRevitalization.TalentSupport

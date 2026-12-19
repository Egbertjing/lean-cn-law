import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第1、2、3、5、14、15、16、17、18条 · 立法目的、定义、要求与家庭实施

2021年10月23日通过，2022年1月1日起施行文本（版本键
2022-01-01），全法共55条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Social.S028）。
主干既有登记第19至21、29、31、34、36、42、43、
48至52条不触碰，在审专题第4、6至13、22至28、
30、32、33、35、37、39、40、41、44、45、46、47、
53、54条不重复；本专题接续其未覆盖的第1、2、3、
5、14、15、16、17、18条。第5条引文止于冒号，
法定五项要求据镜像条件字段拆作八个子项入参
（第二项拆为尊重人格尊严、保护隐私权和个人
信息、保障合法权益，第三项拆为遵循特点与贯
彻科学理念方法）并披露，不编造各项原文，等
要求不穷尽；拆分不改变五项整体成立条件。第16条六项内容与
第17条九项方式方法镜像未逐句收录，只核引言、
不逐项建模、不编造。第38条镜像引文含损坏字符，
不引用、不建模。第55条施行条款按仓库统一效力
事件机制处理，本专题不另写本地日期比较，待共享
效力事件登记覆盖 cn_06_028 后绑定，故不在本
专题范围内。

本专题只核上述九条：第1条立法目的；第2条家庭
教育定义；第3条根本任务与文化弘扬；第5条家庭
教育要求；第14条主体责任与家庭成员协助配合；
第15条家庭建设与家庭环境；第16条按年龄段特点
以内容为指引；第17条关注发展状况、尊重权利与
合理运用方式方法；第18条理念、学习与能力提高。
每项以主体类别为独立入参门控（第1条以四项目、
第3条以立德树人根本任务为门控），第15条第一
项为两类主体整体、第二与第四项分别为父母或
者其他监护人单独与其他家庭成员单独的义务、
第三项为任一主体与任一行为，并列主体、
行为与处置逐项独立入参；合取与析取为强克莱尼
语义，任一析取分支确立时析取即确立，未定只在
可能影响结果时传播、不塌陷为否定、也不污染
无关结论。或者关系不建模为同时必然发生，等字
列举不穷尽。结论字段依次为第一至第四项职责
或者触发状态；否定只表示本条该项未触发，不
表示其他条文无相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.PurposeDefinitionImplementation
open CnLaw CnLaw.Organization

/-- 立法目的、定义、要求与家庭实施结论：第一至第四项职责或者触发状态。 -/
@[legal_model] structure FamilyEducationPurposeOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 1, "1"⟩, "为了发扬中华民族重视家庭教育的优良传统，引导全社会注重家庭、家教、家风，增进家庭幸福与社会和谐，培养德智体美劳全面发展的社会主义建设者和接班人，制定本法。"⟩
     methods := [.literal]
     conclusion := "为了发扬中华民族重视家庭教育的优良传统，引导全社会注重家庭、家教、家风，增进家庭幸福与社会和谐，培养德智体美劳全面发展的社会主义建设者和接班人，制定本法。"
     scopeNote := "只核第1条立法目的四项：第一项为四项目的合取，第二项为发扬优良传统与引导全社会注重家庭、家教、家风的合取，第三项为四项目任一的析取，第四项为培养德智体美劳全面发展的社会主义建设者和接班人；目的认定为外部事实，否定只表示本条该项未触发，不表示立法目的不存在。"
     externalFacts := ["是否发扬中华民族重视家庭教育的优良传统", "是否引导全社会注重家庭、家教、家风", "是否增进家庭幸福与社会和谐", "是否培养德智体美劳全面发展的社会主义建设者和接班人"] },
   fun tradition guideSociety harmony cultivateBuilders => ⟨(((tradition.and guideSociety).and harmony).and cultivateBuilders), (tradition.and guideSociety), (((tradition.or guideSociety).or harmony).or cultivateBuilders), cultivateBuilders⟩⟩

theorem article1_established :
    article1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article1_gates :
    article1.expected .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .established, .established⟩ ∧
    article1.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article1.expected .established .negated .negated .negated = ⟨.negated, .negated, .established, .negated⟩ ∧
    article1.expected .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article1_characterization (tradition : FactStatus) (guideSociety : FactStatus) (harmony : FactStatus) (cultivateBuilders : FactStatus) :
    article1.expected tradition guideSociety harmony cultivateBuilders = ⟨(((tradition.and guideSociety).and harmony).and cultivateBuilders), (tradition.and guideSociety), (((tradition.or guideSociety).or harmony).or cultivateBuilders), cultivateBuilders⟩ :=
  rfl

@[legal_model] def article2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 2, "1"⟩, "本法所称家庭教育，是指父母或者其他监护人为促进未成年人全面健康成长，对其实施的道德品质、身体素质、生活技能、文化修养、行为习惯等方面的培育、引导和影响。"⟩
     methods := [.literal]
     conclusion := "本法所称家庭教育，是指父母或者其他监护人为促进未成年人全面健康成长，对其实施的道德品质、身体素质、生活技能、文化修养、行为习惯等方面的培育、引导和影响。"
     scopeNote := "只核第2条家庭教育定义：第一项为主体、促进未成年人全面健康成长目的、道德品质等方面与培育引导影响的合取，第二项为主体与促进目的的合取，第三项为主体与促进目的或者培育引导影响任一的合取，第四项为主体与培育、引导和影响的合取；等方面的列举不穷尽，主体与目的认定为外部事实。"
     externalFacts := ["主体是否为父母或者其他监护人", "是否以为促进未成年人全面健康成长为目的", "是否涉及道德品质、身体素质、生活技能、文化修养、行为习惯等方面", "是否实施培育、引导和影响"] },
   fun subject promoteGrowth aspects cultivation => ⟨(((subject.and promoteGrowth).and aspects).and cultivation), (subject.and promoteGrowth), (subject.and ((promoteGrowth.or aspects).or cultivation)), (subject.and cultivation)⟩⟩

theorem article2_established :
    article2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article2_gates :
    article2.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article2.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article2.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article2.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article2.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article2.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article2.expected .established .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article2.expected .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article2_characterization (subject : FactStatus) (promoteGrowth : FactStatus) (aspects : FactStatus) (cultivation : FactStatus) :
    article2.expected subject promoteGrowth aspects cultivation = ⟨(((subject.and promoteGrowth).and aspects).and cultivation), (subject.and promoteGrowth), (subject.and ((promoteGrowth.or aspects).or cultivation)), (subject.and cultivation)⟩ :=
  rfl

@[legal_model] def article3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 3, "1"⟩, "家庭教育以立德树人为根本任务，培育和践行社会主义核心价值观，弘扬中华民族优秀传统文化、革命文化、社会主义先进文化，促进未成年人健康成长。"⟩
     methods := [.literal]
     conclusion := "家庭教育以立德树人为根本任务，培育和践行社会主义核心价值观，弘扬中华民族优秀传统文化、革命文化、社会主义先进文化，促进未成年人健康成长。"
     scopeNote := "只核第3条：第一项为立德树人根本任务、培育践行社会主义核心价值观、弘扬三种文化与促进未成年人健康成长的合取，第二项为根本任务与核心价值观的合取，第三项为根本任务与弘扬优秀传统文化、革命文化或者社会主义先进文化任一的合取，第四项为根本任务与促进未成年人健康成长的合取；三种文化并列独立入参。"
     externalFacts := ["是否以立德树人为根本任务", "是否培育和践行社会主义核心价值观", "是否弘扬中华民族优秀传统文化", "是否弘扬革命文化", "是否弘扬社会主义先进文化", "是否促进未成年人健康成长"] },
   fun fundamentalTask coreValues traditionalCulture revolutionaryCulture advancedCulture healthyGrowth => ⟨(((((fundamentalTask.and coreValues).and traditionalCulture).and revolutionaryCulture).and advancedCulture).and healthyGrowth), (fundamentalTask.and coreValues), (fundamentalTask.and ((((coreValues.or traditionalCulture).or revolutionaryCulture).or advancedCulture).or healthyGrowth)), (fundamentalTask.and healthyGrowth)⟩⟩

theorem article3_established :
    article3.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article3.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article3_gates :
    article3.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article3.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article3.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article3.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article3.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article3.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article3.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article3.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article3_characterization (fundamentalTask : FactStatus) (coreValues : FactStatus) (traditionalCulture : FactStatus) (revolutionaryCulture : FactStatus) (advancedCulture : FactStatus) (healthyGrowth : FactStatus) :
    article3.expected fundamentalTask coreValues traditionalCulture revolutionaryCulture advancedCulture healthyGrowth = ⟨(((((fundamentalTask.and coreValues).and traditionalCulture).and revolutionaryCulture).and advancedCulture).and healthyGrowth), (fundamentalTask.and coreValues), (fundamentalTask.and ((((coreValues.or traditionalCulture).or revolutionaryCulture).or advancedCulture).or healthyGrowth)), (fundamentalTask.and healthyGrowth)⟩ :=
  rfl

@[legal_model] def article5 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 5, "1"⟩, "家庭教育应当符合以下要求："⟩
     methods := [.literal]
     conclusion := "家庭教育应当符合以下要求："
     scopeNote := "只核第5条：引文止于冒号，镜像未逐句收录各项原文，法定五项要求据镜像条件字段拆作八个子项入参并披露（第二项拆三、第三项拆二），拆分不改变五项整体成立条件，不编造各项原文；第一项为主体与八项要求的合取，第二项为主体与尊重未成年人身心发展规律和个体差异的合取，第三项为主体与八项要求任一的合取，第四项为主体与结合实际情况采取灵活多样的措施的合取；等要求列举不穷尽。"
     externalFacts := ["是否为家庭教育", "是否尊重未成年人身心发展规律和个体差异", "是否尊重未成年人人格尊严", "是否保护未成年人隐私权和个人信息", "是否保障未成年人合法权益", "是否遵循家庭教育特点", "是否贯彻科学的家庭教育理念和方法", "是否使家庭教育与学校教育和社会教育紧密结合、协调一致", "是否结合实际情况采取灵活多样的措施"] },
   fun subject respectDevelopment respectDignity protectPrivacy protectRights followCharacteristics scientificMethods coordinateEducation flexibleMeasures => ⟨((((((((subject.and respectDevelopment).and respectDignity).and protectPrivacy).and protectRights).and followCharacteristics).and scientificMethods).and coordinateEducation).and flexibleMeasures), (subject.and respectDevelopment), (subject.and (((((((respectDevelopment.or respectDignity).or protectPrivacy).or protectRights).or followCharacteristics).or scientificMethods).or coordinateEducation).or flexibleMeasures)), (subject.and flexibleMeasures)⟩⟩

theorem article5_established :
    article5.expected .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article5.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article5.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article5_gates :
    article5.expected .negated .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article5.expected .undetermined .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article5.expected .established .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article5.expected .established .established .established .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article5.expected .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article5.expected .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article5.expected .established .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article5.expected .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article5_characterization (subject : FactStatus) (respectDevelopment : FactStatus) (respectDignity : FactStatus) (protectPrivacy : FactStatus) (protectRights : FactStatus) (followCharacteristics : FactStatus) (scientificMethods : FactStatus) (coordinateEducation : FactStatus) (flexibleMeasures : FactStatus) :
    article5.expected subject respectDevelopment respectDignity protectPrivacy protectRights followCharacteristics scientificMethods coordinateEducation flexibleMeasures = ⟨((((((((subject.and respectDevelopment).and respectDignity).and protectPrivacy).and protectRights).and followCharacteristics).and scientificMethods).and coordinateEducation).and flexibleMeasures), (subject.and respectDevelopment), (subject.and (((((((respectDevelopment.or respectDignity).or protectPrivacy).or protectRights).or followCharacteristics).or scientificMethods).or coordinateEducation).or flexibleMeasures)), (subject.and flexibleMeasures)⟩ :=
  rfl

@[legal_model] def article14Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 14, "1"⟩, "父母或者其他监护人应当树立家庭是第一个课堂、家长是第一任老师的责任意识，承担对未成年人实施家庭教育的主体责任，用正确思想、方法和行为教育未成年人养成良好思想、品行和习惯。"⟩
     methods := [.literal]
     conclusion := "父母或者其他监护人应当树立家庭是第一个课堂、家长是第一任老师的责任意识，承担对未成年人实施家庭教育的主体责任，用正确思想、方法和行为教育未成年人养成良好思想、品行和习惯。"
     scopeNote := "只核第14条第1款：第一项为主体、责任意识、主体责任与用正确思想方法和行为教育未成年人养成良好思想品行习惯的合取，第二项为主体与责任意识的合取，第三项为主体与责任意识、主体责任或者教育养成任一的合取，第四项为主体与教育养成的合取；正确思想、方法和行为的认定为外部事实。"
     externalFacts := ["主体是否为父母或者其他监护人", "是否树立家庭是第一个课堂、家长是第一任老师的责任意识", "是否承担对未成年人实施家庭教育的主体责任", "是否用正确思想、方法和行为教育未成年人养成良好思想、品行和习惯"] },
   fun subject responsibilityAwareness mainResponsibility educateHabits => ⟨(((subject.and responsibilityAwareness).and mainResponsibility).and educateHabits), (subject.and responsibilityAwareness), (subject.and ((responsibilityAwareness.or mainResponsibility).or educateHabits)), (subject.and educateHabits)⟩⟩

theorem article14Paragraph1_established :
    article14Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article14Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article14Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article14Paragraph1_gates :
    article14Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article14Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article14Paragraph1.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article14Paragraph1.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article14Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article14Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article14Paragraph1.expected .established .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article14Paragraph1.expected .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article14Paragraph1_characterization (subject : FactStatus) (responsibilityAwareness : FactStatus) (mainResponsibility : FactStatus) (educateHabits : FactStatus) :
    article14Paragraph1.expected subject responsibilityAwareness mainResponsibility educateHabits = ⟨(((subject.and responsibilityAwareness).and mainResponsibility).and educateHabits), (subject.and responsibilityAwareness), (subject.and ((responsibilityAwareness.or mainResponsibility).or educateHabits)), (subject.and educateHabits)⟩ :=
  rfl

@[legal_model] def article14Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 14, "2"⟩, "共同生活的具有完全民事行为能力的其他家庭成员应当协助和配合未成年人的父母或者其他监护人实施家庭教育。"⟩
     methods := [.literal]
     conclusion := "共同生活的具有完全民事行为能力的其他家庭成员应当协助和配合未成年人的父母或者其他监护人实施家庭教育。"
     scopeNote := "只核第14条第2款：第一项为共同生活、具有完全民事行为能力、其他家庭成员与协助、配合实施家庭教育的合取，第二项为三项主体条件与协助的合取，第三项为三项主体条件与协助或者配合任一的合取，第四项为三项主体条件与配合的合取；共同生活与完全民事行为能力为独立主体条件入参。"
     externalFacts := ["是否共同生活", "是否具有完全民事行为能力", "主体是否为其他家庭成员", "是否协助未成年人的父母或者其他监护人实施家庭教育", "是否配合未成年人的父母或者其他监护人实施家庭教育"] },
   fun coLiving fullCapacity otherFamilyMember assist cooperate => ⟨((((coLiving.and fullCapacity).and otherFamilyMember).and assist).and cooperate), (((coLiving.and fullCapacity).and otherFamilyMember).and assist), (((coLiving.and fullCapacity).and otherFamilyMember).and (assist.or cooperate)), (((coLiving.and fullCapacity).and otherFamilyMember).and cooperate)⟩⟩

theorem article14Paragraph2_established :
    article14Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article14Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article14Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article14Paragraph2_gates :
    article14Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article14Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article14Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article14Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article14Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article14Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article14Paragraph2.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article14Paragraph2.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article14Paragraph2_characterization (coLiving : FactStatus) (fullCapacity : FactStatus) (otherFamilyMember : FactStatus) (assist : FactStatus) (cooperate : FactStatus) :
    article14Paragraph2.expected coLiving fullCapacity otherFamilyMember assist cooperate = ⟨((((coLiving.and fullCapacity).and otherFamilyMember).and assist).and cooperate), (((coLiving.and fullCapacity).and otherFamilyMember).and assist), (((coLiving.and fullCapacity).and otherFamilyMember).and (assist.or cooperate)), (((coLiving.and fullCapacity).and otherFamilyMember).and cooperate)⟩ :=
  rfl

@[legal_model] def article15 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 15, "1"⟩, "未成年人的父母或者其他监护人及其他家庭成员应当注重家庭建设，培育积极健康的家庭文化，树立和传承优良家风，弘扬中华民族家庭美德，共同构建文明、和睦的家庭关系，为未成年人健康成长营造良好的家庭环境。"⟩
     methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人及其他家庭成员应当注重家庭建设，培育积极健康的家庭文化，树立和传承优良家风，弘扬中华民族家庭美德，共同构建文明、和睦的家庭关系，为未成年人健康成长营造良好的家庭环境。"
     scopeNote := "只核第15条：第一项为两类主体整体与注重家庭建设、培育家庭文化、树立传承优良家风、弘扬家庭美德、构建家庭关系、营造家庭环境六项行为的合取，第二项为父母或者其他监护人单独与六项行为的合取，第三项为两类主体任一与六项行为任一的合取，第四项为其他家庭成员单独与六项行为的合取；两类主体是两个不同对象、非同一人兼具相斥身份，没有其他家庭成员时第一、四项否定而第二项仍可成立，父母或者其他监护人单独考查与其他家庭成员单独考查分别见第二、四项。"
     externalFacts := ["主体是否为未成年人的父母或者其他监护人", "主体是否为其他家庭成员", "是否注重家庭建设", "是否培育积极健康的家庭文化", "是否树立和传承优良家风", "是否弘扬中华民族家庭美德", "是否共同构建文明、和睦的家庭关系", "是否为未成年人健康成长营造良好的家庭环境"] },
   fun parentsGuardians otherMembers familyBuilding familyCulture familyTradition familyVirtues familyRelations familyEnvironment => ⟨(((((((parentsGuardians.and otherMembers).and familyBuilding).and familyCulture).and familyTradition).and familyVirtues).and familyRelations).and familyEnvironment), ((((((parentsGuardians.and familyBuilding).and familyCulture).and familyTradition).and familyVirtues).and familyRelations).and familyEnvironment), ((parentsGuardians.or otherMembers).and (((((familyBuilding.or familyCulture).or familyTradition).or familyVirtues).or familyRelations).or familyEnvironment)), ((((((otherMembers.and familyBuilding).and familyCulture).and familyTradition).and familyVirtues).and familyRelations).and familyEnvironment)⟩⟩

theorem article15_established :
    article15.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article15.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article15.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article15_gates :
    article15.expected .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article15.expected .undetermined .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .established, .established⟩ ∧
    article15.expected .established .negated .established .established .established .established .established .established = ⟨.negated, .established, .established, .negated⟩ ∧
    article15.expected .established .established .established .established .negated .established .established .established = ⟨.negated, .negated, .established, .negated⟩ ∧
    article15.expected .established .established .established .established .established .established .established .negated = ⟨.negated, .negated, .established, .negated⟩ ∧
    article15.expected .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .undetermined, .established, .undetermined⟩ ∧
    article15.expected .established .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article15.expected .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article15_characterization (parentsGuardians : FactStatus) (otherMembers : FactStatus) (familyBuilding : FactStatus) (familyCulture : FactStatus) (familyTradition : FactStatus) (familyVirtues : FactStatus) (familyRelations : FactStatus) (familyEnvironment : FactStatus) :
    article15.expected parentsGuardians otherMembers familyBuilding familyCulture familyTradition familyVirtues familyRelations familyEnvironment = ⟨(((((((parentsGuardians.and otherMembers).and familyBuilding).and familyCulture).and familyTradition).and familyVirtues).and familyRelations).and familyEnvironment), ((((((parentsGuardians.and familyBuilding).and familyCulture).and familyTradition).and familyVirtues).and familyRelations).and familyEnvironment), ((parentsGuardians.or otherMembers).and (((((familyBuilding.or familyCulture).or familyTradition).or familyVirtues).or familyRelations).or familyEnvironment)), ((((((otherMembers.and familyBuilding).and familyCulture).and familyTradition).and familyVirtues).and familyRelations).and familyEnvironment)⟩ :=
  rfl

@[legal_model] def article16 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 16, "1"⟩, "未成年人的父母或者其他监护人应当针对不同年龄段未成年人的身心发展特点，以下列内容为指引，开展家庭教育："⟩
     methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人应当针对不同年龄段未成年人的身心发展特点，以下列内容为指引，开展家庭教育："
     scopeNote := "只核第16条引言：引文止于冒号，镜像未逐句收录下列六项内容原文，不编造、不逐项建模；第一项为主体、针对不同年龄段身心发展特点、以下列内容为指引与开展家庭教育的合取，第二项为主体与针对特点的合取，第三项为主体与针对特点、内容指引或者开展家庭教育任一的合取，第四项为主体与开展家庭教育的合取。"
     externalFacts := ["主体是否为未成年人的父母或者其他监护人", "是否针对不同年龄段未成年人的身心发展特点", "是否以下列内容为指引", "是否开展家庭教育"] },
   fun subject ageCharacteristics guidanceContent conductEducation => ⟨(((subject.and ageCharacteristics).and guidanceContent).and conductEducation), (subject.and ageCharacteristics), (subject.and ((ageCharacteristics.or guidanceContent).or conductEducation)), (subject.and conductEducation)⟩⟩

theorem article16_established :
    article16.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article16.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article16.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article16_gates :
    article16.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article16.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article16.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article16.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article16.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article16.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article16.expected .established .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article16.expected .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article16_characterization (subject : FactStatus) (ageCharacteristics : FactStatus) (guidanceContent : FactStatus) (conductEducation : FactStatus) :
    article16.expected subject ageCharacteristics guidanceContent conductEducation = ⟨(((subject.and ageCharacteristics).and guidanceContent).and conductEducation), (subject.and ageCharacteristics), (subject.and ((ageCharacteristics.or guidanceContent).or conductEducation)), (subject.and conductEducation)⟩ :=
  rfl

@[legal_model] def article17 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 17, "1"⟩, "未成年人的父母或者其他监护人实施家庭教育，应当关注未成年人的生理、心理、智力发展状况，尊重其参与相关家庭事务和发表意见的权利，合理运用以下方式方法："⟩
     methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人实施家庭教育，应当关注未成年人的生理、心理、智力发展状况，尊重其参与相关家庭事务和发表意见的权利，合理运用以下方式方法："
     scopeNote := "只核第17条引言：引文止于冒号，镜像未逐句收录以下九项方式方法原文，不编造、不逐项建模；第一项为主体、实施家庭教育、关注生理心理智力发展状况、尊重参与家庭事务和发表意见权利与合理运用方式方法的合取，第二项为主体、实施家庭教育与关注发展状况的合取，第三项为主体、实施家庭教育与关注、尊重权利或者合理运用任一的合取，第四项为主体、实施家庭教育与合理运用方式方法的合取；合理认定为外部事实。"
     externalFacts := ["主体是否为未成年人的父母或者其他监护人", "是否实施家庭教育", "是否关注未成年人的生理、心理、智力发展状况", "是否尊重未成年人参与相关家庭事务和发表意见的权利", "是否合理运用以下方式方法"] },
   fun subject implementEducation attentionDevelopment respectRights reasonableMethods => ⟨((((subject.and implementEducation).and attentionDevelopment).and respectRights).and reasonableMethods), ((subject.and implementEducation).and attentionDevelopment), ((subject.and implementEducation).and ((attentionDevelopment.or respectRights).or reasonableMethods)), ((subject.and implementEducation).and reasonableMethods)⟩⟩

theorem article17_established :
    article17.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article17.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article17.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article17_gates :
    article17.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article17.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article17.expected .established .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article17.expected .established .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article17.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article17.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article17.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article17.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article17_characterization (subject : FactStatus) (implementEducation : FactStatus) (attentionDevelopment : FactStatus) (respectRights : FactStatus) (reasonableMethods : FactStatus) :
    article17.expected subject implementEducation attentionDevelopment respectRights reasonableMethods = ⟨((((subject.and implementEducation).and attentionDevelopment).and respectRights).and reasonableMethods), ((subject.and implementEducation).and attentionDevelopment), ((subject.and implementEducation).and ((attentionDevelopment.or respectRights).or reasonableMethods)), ((subject.and implementEducation).and reasonableMethods)⟩ :=
  rfl

@[legal_model] def article18 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationPurposeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 18, "1"⟩, "未成年人的父母或者其他监护人应当树立正确的家庭教育理念，自觉学习家庭教育知识，在孕期和未成年人进入婴幼儿照护服务机构、幼儿园、中小学校等重要时段进行有针对性的学习，掌握科学的家庭教育方法，提高家庭教育的能力。"⟩
     methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人应当树立正确的家庭教育理念，自觉学习家庭教育知识，在孕期和未成年人进入婴幼儿照护服务机构、幼儿园、中小学校等重要时段进行有针对性的学习，掌握科学的家庭教育方法，提高家庭教育的能力。"
     scopeNote := "只核第18条：第一项为主体、树立正确理念、自觉学习知识、重要时段有针对性学习、掌握科学方法与提高能力的合取，第二项为主体与树立正确家庭教育理念的合取，第三项为主体与五项行为任一的合取，第四项为主体与提高家庭教育能力的合取；等重要时段列举不穷尽，正确与科学的认定为外部事实。"
     externalFacts := ["主体是否为未成年人的父母或者其他监护人", "是否树立正确的家庭教育理念", "是否自觉学习家庭教育知识", "是否在孕期和未成年人进入婴幼儿照护服务机构、幼儿园、中小学校等重要时段进行有针对性的学习", "是否掌握科学的家庭教育方法", "是否提高家庭教育的能力"] },
   fun subject correctConcept learnKnowledge targetedLearning masterMethods improveAbility => ⟨(((((subject.and correctConcept).and learnKnowledge).and targetedLearning).and masterMethods).and improveAbility), (subject.and correctConcept), (subject.and ((((correctConcept.or learnKnowledge).or targetedLearning).or masterMethods).or improveAbility)), (subject.and improveAbility)⟩⟩

theorem article18_established :
    article18.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article18.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article18.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article18_gates :
    article18.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article18.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article18.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article18.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article18.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article18.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article18.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article18.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article18_characterization (subject : FactStatus) (correctConcept : FactStatus) (learnKnowledge : FactStatus) (targetedLearning : FactStatus) (masterMethods : FactStatus) (improveAbility : FactStatus) :
    article18.expected subject correctConcept learnKnowledge targetedLearning masterMethods improveAbility = ⟨(((((subject.and correctConcept).and learnKnowledge).and targetedLearning).and masterMethods).and improveAbility), (subject.and correctConcept), (subject.and ((((correctConcept.or learnKnowledge).or targetedLearning).or masterMethods).or improveAbility)), (subject.and improveAbility)⟩ :=
  rfl

end CnLaw.Semantics.Social.FamilyEducation.PurposeDefinitionImplementation

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第44、45、46、47、53、54条 · 社会协同指导与法律责任触发

2021年10月23日通过，2022年1月1日起施行文本（版本键
2022-01-01），全法共55条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Social.S028）。
主干既有登记第19至21、29、31、34、36、42、43、
48至52条不触碰，在审专题第22至28、30、32、33、
35、37、39、40、41条不重复；本专题接续其未覆盖
的第44、45、46、47、53、54条。第38条镜像引文含
损坏字符，本专题不引用、不建模，待语料修复后另行
核验。第55条施行条款按仓库统一效力事件机制处理，
本专题不另写本地日期比较，待共享效力事件登记覆盖
cn_06_028 后绑定，故不在本专题范围内。

本专题只核上述六条：第44条婴幼儿照护与早期教育
机构指导服务；第45条医疗保健机构宣传指导；第46条
公共文化服务机构、爱国主义教育基地与新闻媒体；
第47条家庭教育服务机构自律管理；第53条家庭教育
过程中实施家庭暴力的责任触发；第54条违反治安管理
与构成犯罪的责任触发。每项均以主体类别为独立入参
门控（第54条以违反本法规定为门控），并列主体、
行为与处置逐项独立入参；合取与析取为强克莱尼
语义，任一析取分支确立时析取即确立，未定只在可能
影响结果时传播、不塌陷为否定、也不污染无关结论。
或者关系不建模为同时必然发生，等字列举不穷尽；
第44条「科学养育指导等」中未指明的其他指导
服务不是第一项成立的必要条件，第四项独立显示
该其他服务是否提供，仅切换该项时第一至第三项
不变。各款 characterization 为完整四元组等式，
gates 为整向量混合对照。
结论字段依次为第一至第四项义务或者触发状态；否定
只表示本条该项未触发，不表示其他条文无相应义务
或者责任，见各模型范围说明。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.SocialSupportLiability
open CnLaw CnLaw.Organization

/-- 社会协同指导与法律责任触发结论：第一至第四项义务或者触发状态。 -/
@[legal_model] structure FamilyEducationSocialOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article44 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSocialOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 44, "1"⟩, "婴幼儿照护服务机构、早期教育服务机构应当为未成年人的父母或者其他监护人提供科学养育指导等家庭教育指导服务。"⟩
     methods := [.literal]
     conclusion := "婴幼儿照护服务机构、早期教育服务机构应当为未成年人的父母或者其他监护人提供科学养育指导等家庭教育指导服务。"
     scopeNote := "只核第44条：第一项为主体、服务对象为未成年人的父母或者其他监护人、提供科学养育指导的合取，第二项为主体与服务对象的合取，第三项为主体与提供科学养育指导的合取，第四项为主体与提供等字所涵盖的其他家庭教育指导服务的合取；「科学养育指导等」中未指明的其他指导服务只是开放列举的延伸、不是第一项成立的必要条件，未另提供其他项目不单独断定未履行，仅切换该项时第一至第三项不变、第四项独立显示；婴幼儿照护服务机构与早期教育服务机构的主体认定、等字范围为外部事实，等字不穷尽。"
     externalFacts := ["主体是否为婴幼儿照护服务机构或者早期教育服务机构", "服务对象是否为未成年人的父母或者其他监护人", "是否提供科学养育指导", "是否提供等字所涵盖的其他家庭教育指导服务（非第一项成立的必要条件）"] },
   fun subject recipient scientificGuidance otherGuidance => ⟨((subject.and recipient).and scientificGuidance), (subject.and recipient), (subject.and scientificGuidance), (subject.and otherGuidance)⟩⟩

theorem article44_established :
    article44.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article44.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article44.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article44_gates :
    article44.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article44.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article44.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article44.expected .established .established .negated .established = ⟨.negated, .established, .negated, .established⟩ ∧
    article44.expected .established .established .established .negated = ⟨.established, .established, .established, .negated⟩ ∧
    article44.expected .established .established .established .undetermined = ⟨.established, .established, .established, .undetermined⟩ ∧
    article44.expected .established .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article44.expected .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article44_characterization (subject : FactStatus) (recipient : FactStatus) (scientificGuidance : FactStatus) (otherGuidance : FactStatus) :
    article44.expected subject recipient scientificGuidance otherGuidance = ⟨((subject.and recipient).and scientificGuidance), (subject.and recipient), (subject.and scientificGuidance), (subject.and otherGuidance)⟩ :=
  rfl


@[legal_model] def article45 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSocialOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 45, "1"⟩, "医疗保健机构在开展婚前保健、孕产期保健、儿童保健、预防接种等服务时，应当对有关成年人、未成年人的父母或者其他监护人开展科学养育知识和婴幼儿早期发展的宣传和指导。"⟩
     methods := [.literal]
     conclusion := "医疗保健机构在开展婚前保健、孕产期保健、儿童保健、预防接种等服务时，应当对有关成年人、未成年人的父母或者其他监护人开展科学养育知识和婴幼儿早期发展的宣传和指导。"
     scopeNote := "只核第45条：第一项为主体、在开展婚前保健等服务时、对象为有关成年人或者未成年人的父母或者其他监护人、开展科学养育知识宣传指导、开展婴幼儿早期发展宣传指导的合取，第二项为主体与服务时机的合取，第三项为主体、时机与任一类对象的合取，第四项为主体、时机与宣传和指导的合取；等服务不穷尽，有关成年人的认定为外部事实。"
     externalFacts := ["主体是否为医疗保健机构", "是否在开展婚前保健、孕产期保健、儿童保健、预防接种等服务时", "对象是否为有关成年人", "对象是否为未成年人的父母或者其他监护人", "是否开展科学养育知识的宣传和指导", "是否开展婴幼儿早期发展的宣传和指导"] },
   fun subject occasion adultRecipient parentRecipient scienceKnowledge earlyDevelopment => ⟨((((subject.and occasion).and (adultRecipient.or parentRecipient)).and scienceKnowledge).and earlyDevelopment), subject.and occasion, (subject.and occasion).and (adultRecipient.or parentRecipient), (subject.and occasion).and (scienceKnowledge.and earlyDevelopment)⟩⟩

theorem article45_established :
    article45.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article45.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article45.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article45_gates :
    article45.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article45.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article45.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article45.expected .established .established .established .negated .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article45.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article45.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article45.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article45.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article45_characterization (subject : FactStatus) (occasion : FactStatus) (adultRecipient : FactStatus) (parentRecipient : FactStatus) (scienceKnowledge : FactStatus) (earlyDevelopment : FactStatus) :
    article45.expected subject occasion adultRecipient parentRecipient scienceKnowledge earlyDevelopment = ⟨((((subject.and occasion).and (adultRecipient.or parentRecipient)).and scienceKnowledge).and earlyDevelopment), (subject.and occasion), ((subject.and occasion).and (adultRecipient.or parentRecipient)), ((subject.and occasion).and (scienceKnowledge.and earlyDevelopment))⟩ :=
  rfl


@[legal_model] def article46Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSocialOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 46, "1"⟩, "图书馆、博物馆、文化馆、纪念馆、美术馆、科技馆、体育场馆、青少年宫、儿童活动中心等公共文化服务机构和爱国主义教育基地每年应当定期开展公益性家庭教育宣传、家庭教育指导服务和实践活动，开发家庭教育类公共文化服务产品。"⟩
     methods := [.literal]
     conclusion := "图书馆、博物馆、文化馆、纪念馆、美术馆、科技馆、体育场馆、青少年宫、儿童活动中心等公共文化服务机构和爱国主义教育基地每年应当定期开展公益性家庭教育宣传、家庭教育指导服务和实践活动，开发家庭教育类公共文化服务产品。"
     scopeNote := "只核第46条第1款：第一项为主体、每年定期、开展公益性家庭教育宣传、开展家庭教育指导服务、开展实践活动、开发家庭教育类公共文化服务产品的合取，第二项为主体与每年定期的合取，第三项为主体与开展宣传、指导服务或者实践活动任一项的合取，第四项为主体与开发产品的合取；等公共文化服务机构不穷尽，每年定期的认定为外部事实。"
     externalFacts := ["主体是否为图书馆等公共文化服务机构或者爱国主义教育基地", "是否每年定期开展", "是否开展公益性家庭教育宣传", "是否开展家庭教育指导服务", "是否开展实践活动", "是否开发家庭教育类公共文化服务产品"] },
   fun subject annualRegular publicity guidanceService practiceActivity developProducts => ⟨(((((subject.and annualRegular).and publicity).and guidanceService).and practiceActivity).and developProducts), subject.and annualRegular, subject.and ((publicity.or guidanceService).or practiceActivity), subject.and developProducts⟩⟩

theorem article46Paragraph1_established :
    article46Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article46Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article46Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article46Paragraph1_gates :
    article46Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article46Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article46Paragraph1.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article46Paragraph1.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article46Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article46Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article46Paragraph1.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article46Paragraph1.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article46Paragraph1_characterization (subject : FactStatus) (annualRegular : FactStatus) (publicity : FactStatus) (guidanceService : FactStatus) (practiceActivity : FactStatus) (developProducts : FactStatus) :
    article46Paragraph1.expected subject annualRegular publicity guidanceService practiceActivity developProducts = ⟨(((((subject.and annualRegular).and publicity).and guidanceService).and practiceActivity).and developProducts), (subject.and annualRegular), (subject.and ((publicity.or guidanceService).or practiceActivity)), (subject.and developProducts)⟩ :=
  rfl


@[legal_model] def article46Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSocialOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 46, "2"⟩, "广播、电视、报刊、互联网等新闻媒体应当宣传正确的家庭教育知识，传播科学的家庭教育理念和方法，营造重视家庭教育的良好社会氛围。"⟩
     methods := [.literal]
     conclusion := "广播、电视、报刊、互联网等新闻媒体应当宣传正确的家庭教育知识，传播科学的家庭教育理念和方法，营造重视家庭教育的良好社会氛围。"
     scopeNote := "只核第46条第2款：第一项为主体、宣传正确的家庭教育知识、传播科学的家庭教育理念、传播科学的家庭教育方法、营造重视家庭教育的良好社会氛围的合取，第二项为主体与宣传正确知识的合取，第三项为主体与传播科学理念或者方法的合取，第四项为主体与营造氛围的合取；等新闻媒体不穷尽，正确与科学的认定为外部事实。"
     externalFacts := ["主体是否为广播、电视、报刊、互联网等新闻媒体", "是否宣传正确的家庭教育知识", "是否传播科学的家庭教育理念", "是否传播科学的家庭教育方法", "是否营造重视家庭教育的良好社会氛围"] },
   fun subject correctKnowledge scientificConcept scientificMethod atmosphere => ⟨((((subject.and correctKnowledge).and scientificConcept).and scientificMethod).and atmosphere), subject.and correctKnowledge, subject.and (scientificConcept.or scientificMethod), subject.and atmosphere⟩⟩

theorem article46Paragraph2_established :
    article46Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article46Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article46Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article46Paragraph2_gates :
    article46Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article46Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article46Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article46Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article46Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article46Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article46Paragraph2.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article46Paragraph2.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article46Paragraph2_characterization (subject : FactStatus) (correctKnowledge : FactStatus) (scientificConcept : FactStatus) (scientificMethod : FactStatus) (atmosphere : FactStatus) :
    article46Paragraph2.expected subject correctKnowledge scientificConcept scientificMethod atmosphere = ⟨((((subject.and correctKnowledge).and scientificConcept).and scientificMethod).and atmosphere), (subject.and correctKnowledge), (subject.and (scientificConcept.or scientificMethod)), (subject.and atmosphere)⟩ :=
  rfl


@[legal_model] def article47 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSocialOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 47, "1"⟩, "家庭教育服务机构应当加强自律管理，制定家庭教育服务规范，组织从业人员培训，提高从业人员的业务素质和能力。"⟩
     methods := [.literal]
     conclusion := "家庭教育服务机构应当加强自律管理，制定家庭教育服务规范，组织从业人员培训，提高从业人员的业务素质和能力。"
     scopeNote := "只核第47条：第一项为主体、加强自律管理、制定家庭教育服务规范、组织从业人员培训、提高从业人员业务素质、提高从业人员能力的合取，第二项为主体与加强自律管理的合取，第三项为主体与制定规范或者组织培训的合取，第四项为主体与提高业务素质和能力的合取。"
     externalFacts := ["主体是否为家庭教育服务机构", "是否加强自律管理", "是否制定家庭教育服务规范", "是否组织从业人员培训", "是否提高从业人员的业务素质", "是否提高从业人员的能力"] },
   fun subject selfDiscipline serviceNorms staffTraining staffQuality staffAbility => ⟨(((((subject.and selfDiscipline).and serviceNorms).and staffTraining).and staffQuality).and staffAbility), subject.and selfDiscipline, subject.and (serviceNorms.or staffTraining), subject.and (staffQuality.and staffAbility)⟩⟩

theorem article47_established :
    article47.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article47.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article47.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article47_gates :
    article47.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article47.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article47.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article47.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article47.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article47.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article47.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article47.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article47_characterization (subject : FactStatus) (selfDiscipline : FactStatus) (serviceNorms : FactStatus) (staffTraining : FactStatus) (staffQuality : FactStatus) (staffAbility : FactStatus) :
    article47.expected subject selfDiscipline serviceNorms staffTraining staffQuality staffAbility = ⟨(((((subject.and selfDiscipline).and serviceNorms).and staffTraining).and staffQuality).and staffAbility), (subject.and selfDiscipline), (subject.and (serviceNorms.or staffTraining)), (subject.and (staffQuality.and staffAbility))⟩ :=
  rfl


@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationSocialOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 53, "1"⟩, "未成年人的父母或者其他监护人在家庭教育过程中对未成年人实施家庭暴力的，依照《中华人民共和国未成年人保护法》、《中华人民共和国反家庭暴力法》等法律的规定追究法律责任。"⟩
     methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人在家庭教育过程中对未成年人实施家庭暴力的，依照《中华人民共和国未成年人保护法》、《中华人民共和国反家庭暴力法》等法律的规定追究法律责任。"
     scopeNote := "只核第53条：第一项为主体为未成年人的父母或者其他监护人、在家庭教育过程中、对未成年人实施家庭暴力的合取，即依照未成年人保护法、反家庭暴力法等法律追究法律责任的触发，第二项为主体与在家庭教育过程中的合取，第三项为主体与实施家庭暴力的合取，第四项为在家庭教育过程中与实施家庭暴力的合取；等法律不穷尽，具体责任形式由所引法律规定、本条不另建模，主体不符或者不在家庭教育过程中时本条未触发、不表示其他法律无责任。"
     externalFacts := ["主体是否为未成年人的父母或者其他监护人", "是否在家庭教育过程中", "是否对未成年人实施家庭暴力"] },
   fun subject inProcess domesticViolence => ⟨(subject.and inProcess).and domesticViolence, subject.and inProcess, subject.and domesticViolence, inProcess.and domesticViolence⟩⟩

theorem article53_established :
    article53.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article53.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article53.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article53_gates :
    article53.expected .negated .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article53.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .established⟩ ∧
    article53.expected .established .negated .established = ⟨.negated, .negated, .established, .negated⟩ ∧
    article53.expected .established .established .negated = ⟨.negated, .established, .negated, .negated⟩ ∧
    article53.expected .established .established .undetermined = ⟨.undetermined, .established, .undetermined, .undetermined⟩ ∧
    article53.expected .established .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article53.expected .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article53_characterization (subject : FactStatus) (inProcess : FactStatus) (domesticViolence : FactStatus) :
    article53.expected subject inProcess domesticViolence = ⟨((subject.and inProcess).and domesticViolence), (subject.and inProcess), (subject.and domesticViolence), (inProcess.and domesticViolence)⟩ :=
  rfl


@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationSocialOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 54, "1"⟩, "违反本法规定，构成违反治安管理行为的，由公安机关依法予以治安管理处罚；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，构成违反治安管理行为的，由公安机关依法予以治安管理处罚；构成犯罪的，依法追究刑事责任。"
     scopeNote := "只核第54条：第一项为违反本法规定与构成违反治安管理行为的合取，即由公安机关依法予以治安管理处罚的触发，第二项为违反本法规定与构成犯罪的合取，即依法追究刑事责任的触发，第三项为违反本法规定与构成违反治安管理行为或者构成犯罪任一的合取，第四项为三者合取；两类构成并列独立入参、或者不建模为同时必然发生，具体处罚与刑罚由治安管理处罚与刑法等规定、本条不另建模。"
     externalFacts := ["是否违反本法规定", "是否构成违反治安管理行为", "是否构成犯罪"] },
   fun violation publicSecurityViolation crime => ⟨violation.and publicSecurityViolation, violation.and crime, violation.and (publicSecurityViolation.or crime), (violation.and publicSecurityViolation).and crime⟩⟩

theorem article54_established :
    article54.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article54.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article54.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article54_gates :
    article54.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article54.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article54.expected .established .negated .established = ⟨.negated, .established, .established, .negated⟩ ∧
    article54.expected .established .established .negated = ⟨.established, .negated, .established, .negated⟩ ∧
    article54.expected .established .established .undetermined = ⟨.established, .undetermined, .established, .undetermined⟩ ∧
    article54.expected .established .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article54.expected .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article54_characterization (violation : FactStatus) (publicSecurityViolation : FactStatus) (crime : FactStatus) :
    article54.expected violation publicSecurityViolation crime = ⟨(violation.and publicSecurityViolation), (violation.and crime), (violation.and (publicSecurityViolation.or crime)), ((violation.and publicSecurityViolation).and crime)⟩ :=
  rfl


end CnLaw.Semantics.Social.FamilyEducation.SocialSupportLiability

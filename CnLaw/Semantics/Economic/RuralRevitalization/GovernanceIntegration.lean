import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第47、48、49、50、52、53条 · 基层群团与社会组织、法治乡村、平安乡村、城乡融合、基础设施与基本公共服务

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰；开放PR中
第1、2、3、5、6、7、8、9条专题、第10、11、12、13条
专题、第15、16、17、18条专题、第19条第2款、第20条、
第21条第1、3款、第22、23条专题、第24、25、26、27、28条
专题、第29、30、31、32、33条专题、第34、35、36、37、
39、40条专题与第41、42、43、44、45、46条专题不重叠，
Issue中无乡村振兴促进法专题。本专题接续第六章组织
振兴第47、48、49条与第七章城乡融合发展第50、52、53条
全部七款；第51条为主干既有登记不重证，第54条起不在
本专题范围内。第74条施行条款按仓库统一效力事件机制
处理，本专题不另写本地日期比较，待共享效力事件
登记覆盖 cn_05_060 后绑定，故不在本专题范围内。

本专题只核上述七款：第47条基层群团组织建设、农村
社会组织支持规范引导与其团结联系服务群众作用；
第48条基层执法队伍、法律顾问与公职律师、公共法律
服务工作室、法治宣传教育、人民调解、矛盾纠纷调处
化解与法治乡村；第49条社会治安防控、农村警务、
平安乡村、公共安全体系与各项安全管理责任；第50条
乡村振兴与新型城镇化协同、城镇乡村整体筹划、功能
空间、布局、基本公共服务体系、县域城乡融合与三项
促进目标；第52条城乡基础设施统筹规划建设管护、
互联互通、能源、饮用水与生产生活需要；第53条第1款
农村社会事业、资源向农村倾斜与基本公共服务均等化，
第2款便民服务体系、数字化智能化、村级设施平台、
服务机构组织、运行机制与服务功能。每项以主体类别
为独立入参门控，并列行为逐项独立入参；合取与析取
为强克莱尼语义，任一析取分支确立时析取即确立，未定
只在可能影响结果时传播、不塌陷为否定、也不污染
无关结论。等字列举不穷尽。结论字段依次为第一至
第四项职责状态；否定只表示本款该项未触发，不表示
其他条文无相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.GovernanceIntegration
open CnLaw CnLaw.Organization

/-- 基层群团与社会组织、法治乡村、平安乡村、城乡融合、基础设施与基本公共服务结论：第一至第四项职责状态。 -/
@[legal_model] structure RuralRevitalizationGovernanceIntegrationOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article47Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGovernanceIntegrationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 47, "1"⟩, "县级以上地方人民政府应当采取措施加强基层群团组织建设，支持、规范和引导农村社会组织发展，发挥基层群团组织、农村社会组织团结群众、联系群众、服务群众等方面的作用。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府应当采取措施加强基层群团组织建设，支持、规范和引导农村社会组织发展，发挥基层群团组织、农村社会组织团结群众、联系群众、服务群众等方面的作用。"
     scopeNote := "只核第47条第1款：第一项为县级以上地方人民政府与采取措施加强基层群团组织建设、支持农村社会组织发展、规范农村社会组织发展、引导农村社会组织发展、发挥基层群团组织、农村社会组织团结群众等方面的作用、发挥基层群团组织、农村社会组织联系群众等方面的作用、发挥基层群团组织、农村社会组织服务群众等方面的作用的合取，第二项为县级以上地方人民政府与采取措施加强基层群团组织建设的合取，第三项为县级以上地方人民政府与7项任一的合取，第四项为县级以上地方人民政府与发挥基层群团组织、农村社会组织服务群众等方面的作用的合取；团结群众、联系群众、服务群众等方面列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为县级以上地方人民政府", "是否采取措施加强基层群团组织建设", "是否支持农村社会组织发展", "是否规范农村社会组织发展", "是否引导农村社会组织发展", "是否发挥基层群团组织、农村社会组织团结群众等方面的作用", "是否发挥基层群团组织、农村社会组织联系群众等方面的作用", "是否发挥基层群团组织、农村社会组织服务群众等方面的作用"] },
   fun subject strengthenGrassrootsMassOrganizations supportRuralSocialOrganizations regulateRuralSocialOrganizations guideRuralSocialOrganizations uniteTheMassesRole connectTheMassesRole serveTheMassesRole => ⟨(((((((subject.and strengthenGrassrootsMassOrganizations).and supportRuralSocialOrganizations).and regulateRuralSocialOrganizations).and guideRuralSocialOrganizations).and uniteTheMassesRole).and connectTheMassesRole).and serveTheMassesRole), (subject.and strengthenGrassrootsMassOrganizations), (subject.and ((((((strengthenGrassrootsMassOrganizations.or supportRuralSocialOrganizations).or regulateRuralSocialOrganizations).or guideRuralSocialOrganizations).or uniteTheMassesRole).or connectTheMassesRole).or serveTheMassesRole)), (subject.and serveTheMassesRole)⟩⟩

theorem article47Paragraph1_established :
    article47Paragraph1.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article47Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article47Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article47Paragraph1_gates :
    (article47Paragraph1.expected .negated .established .established .established .established .established .established .established).first = .negated ∧
    (article47Paragraph1.expected .negated .established .established .established .established .established .established .established).third = .negated ∧
    (article47Paragraph1.expected .undetermined .established .established .established .established .established .established .established).first = .undetermined ∧
    (article47Paragraph1.expected .undetermined .established .established .established .established .established .established .established).third = .undetermined ∧
    (article47Paragraph1.expected .established .negated .established .established .established .established .established .established).first = .negated ∧
    (article47Paragraph1.expected .established .negated .established .established .established .established .established .established).third = .established ∧
    (article47Paragraph1.expected .established .negated .established .established .established .established .established .established).second = .negated ∧
    (article47Paragraph1.expected .established .undetermined .established .established .established .established .established .established).first = .undetermined ∧
    (article47Paragraph1.expected .established .undetermined .established .established .established .established .established .established).third = .established ∧
    (article47Paragraph1.expected .established .undetermined .established .established .established .established .established .established).second = .undetermined ∧
    article47Paragraph1.expected .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article47Paragraph1.expected .undetermined .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article47Paragraph1.expected .established .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article47Paragraph1.expected .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article47Paragraph1.expected .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article47Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article47Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide +kernel

theorem article47Paragraph1_characterization (subject : FactStatus) (strengthenGrassrootsMassOrganizations : FactStatus) (supportRuralSocialOrganizations : FactStatus) (regulateRuralSocialOrganizations : FactStatus) (guideRuralSocialOrganizations : FactStatus) (uniteTheMassesRole : FactStatus) (connectTheMassesRole : FactStatus) (serveTheMassesRole : FactStatus) :
    article47Paragraph1.expected subject strengthenGrassrootsMassOrganizations supportRuralSocialOrganizations regulateRuralSocialOrganizations guideRuralSocialOrganizations uniteTheMassesRole connectTheMassesRole serveTheMassesRole = ⟨(((((((subject.and strengthenGrassrootsMassOrganizations).and supportRuralSocialOrganizations).and regulateRuralSocialOrganizations).and guideRuralSocialOrganizations).and uniteTheMassesRole).and connectTheMassesRole).and serveTheMassesRole), (subject.and strengthenGrassrootsMassOrganizations), (subject.and (((((((strengthenGrassrootsMassOrganizations.or supportRuralSocialOrganizations).or regulateRuralSocialOrganizations).or guideRuralSocialOrganizations).or uniteTheMassesRole).or connectTheMassesRole).or serveTheMassesRole))), (subject.and serveTheMassesRole)⟩ :=
  rfl

@[legal_model] def article48Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGovernanceIntegrationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 48, "1"⟩, "地方各级人民政府应当加强基层执法队伍建设，鼓励乡镇人民政府根据需要设立法律顾问和公职律师，鼓励有条件的地方在村民委员会建立公共法律服务工作室，深入开展法治宣传教育和人民调解工作，健全乡村矛盾纠纷调处化解机制，推进法治乡村建设。"⟩
     methods := [.literal]
     conclusion := "地方各级人民政府应当加强基层执法队伍建设，鼓励乡镇人民政府根据需要设立法律顾问和公职律师，鼓励有条件的地方在村民委员会建立公共法律服务工作室，深入开展法治宣传教育和人民调解工作，健全乡村矛盾纠纷调处化解机制，推进法治乡村建设。"
     scopeNote := "只核第48条第1款：第一项为地方各级人民政府与加强基层执法队伍建设、鼓励乡镇人民政府根据需要设立法律顾问、鼓励乡镇人民政府根据需要设立公职律师、鼓励有条件的地方在村民委员会建立公共法律服务工作室、深入开展法治宣传教育、深入开展人民调解工作、健全乡村矛盾纠纷调处化解机制、推进法治乡村建设的合取，第二项为地方各级人民政府与加强基层执法队伍建设的合取，第三项为地方各级人民政府与8项任一的合取，第四项为地方各级人民政府与推进法治乡村建设的合取；鼓励设立法律顾问和公职律师以根据需要为限、鼓励建立公共法律服务工作室以有条件的地方为限，限定语保留在入参中；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为地方各级人民政府", "是否加强基层执法队伍建设", "是否鼓励乡镇人民政府根据需要设立法律顾问", "是否鼓励乡镇人民政府根据需要设立公职律师", "是否鼓励有条件的地方在村民委员会建立公共法律服务工作室", "是否深入开展法治宣传教育", "是否深入开展人民调解工作", "是否健全乡村矛盾纠纷调处化解机制", "是否推进法治乡村建设"] },
   fun subject strengthenGrassrootsLawEnforcement encourageTownshipLegalAdvisers encourageTownshipGovernmentLawyers encourageVillageLegalServiceStudios ruleOfLawPublicityEducation peoplesMediationWork ruralDisputeResolutionMechanism ruleOfLawCountryside => ⟨((((((((subject.and strengthenGrassrootsLawEnforcement).and encourageTownshipLegalAdvisers).and encourageTownshipGovernmentLawyers).and encourageVillageLegalServiceStudios).and ruleOfLawPublicityEducation).and peoplesMediationWork).and ruralDisputeResolutionMechanism).and ruleOfLawCountryside), (subject.and strengthenGrassrootsLawEnforcement), (subject.and (((((((strengthenGrassrootsLawEnforcement.or encourageTownshipLegalAdvisers).or encourageTownshipGovernmentLawyers).or encourageVillageLegalServiceStudios).or ruleOfLawPublicityEducation).or peoplesMediationWork).or ruralDisputeResolutionMechanism).or ruleOfLawCountryside)), (subject.and ruleOfLawCountryside)⟩⟩

theorem article48Paragraph1_established :
    article48Paragraph1.expected .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article48Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article48Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article48Paragraph1_gates :
    (article48Paragraph1.expected .negated .established .established .established .established .established .established .established .established).first = .negated ∧
    (article48Paragraph1.expected .negated .established .established .established .established .established .established .established .established).third = .negated ∧
    (article48Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article48Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established).third = .undetermined ∧
    (article48Paragraph1.expected .established .negated .established .established .established .established .established .established .established).first = .negated ∧
    (article48Paragraph1.expected .established .negated .established .established .established .established .established .established .established).third = .established ∧
    (article48Paragraph1.expected .established .negated .established .established .established .established .established .established .established).second = .negated ∧
    (article48Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established).first = .undetermined ∧
    (article48Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established).third = .established ∧
    (article48Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established).second = .undetermined ∧
    article48Paragraph1.expected .negated .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article48Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article48Paragraph1.expected .established .established .established .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article48Paragraph1.expected .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article48Paragraph1.expected .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article48Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article48Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide +kernel

theorem article48Paragraph1_characterization (subject : FactStatus) (strengthenGrassrootsLawEnforcement : FactStatus) (encourageTownshipLegalAdvisers : FactStatus) (encourageTownshipGovernmentLawyers : FactStatus) (encourageVillageLegalServiceStudios : FactStatus) (ruleOfLawPublicityEducation : FactStatus) (peoplesMediationWork : FactStatus) (ruralDisputeResolutionMechanism : FactStatus) (ruleOfLawCountryside : FactStatus) :
    article48Paragraph1.expected subject strengthenGrassrootsLawEnforcement encourageTownshipLegalAdvisers encourageTownshipGovernmentLawyers encourageVillageLegalServiceStudios ruleOfLawPublicityEducation peoplesMediationWork ruralDisputeResolutionMechanism ruleOfLawCountryside = ⟨((((((((subject.and strengthenGrassrootsLawEnforcement).and encourageTownshipLegalAdvisers).and encourageTownshipGovernmentLawyers).and encourageVillageLegalServiceStudios).and ruleOfLawPublicityEducation).and peoplesMediationWork).and ruralDisputeResolutionMechanism).and ruleOfLawCountryside), (subject.and strengthenGrassrootsLawEnforcement), (subject.and ((((((((strengthenGrassrootsLawEnforcement.or encourageTownshipLegalAdvisers).or encourageTownshipGovernmentLawyers).or encourageVillageLegalServiceStudios).or ruleOfLawPublicityEducation).or peoplesMediationWork).or ruralDisputeResolutionMechanism).or ruleOfLawCountryside))), (subject.and ruleOfLawCountryside)⟩ :=
  rfl

@[legal_model] def article49Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGovernanceIntegrationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 49, "1"⟩, "地方各级人民政府应当健全农村社会治安防控体系，加强农村警务工作，推动平安乡村建设；健全农村公共安全体系，强化农村公共卫生、安全生产、防灾减灾救灾、应急救援、应急广播、食品、药品、交通、消防等安全管理责任。"⟩
     methods := [.literal]
     conclusion := "地方各级人民政府应当健全农村社会治安防控体系，加强农村警务工作，推动平安乡村建设；健全农村公共安全体系，强化农村公共卫生、安全生产、防灾减灾救灾、应急救援、应急广播、食品、药品、交通、消防等安全管理责任。"
     scopeNote := "只核第49条第1款：第一项为地方各级人民政府与健全农村社会治安防控体系、加强农村警务工作、推动平安乡村建设、健全农村公共安全体系、强化农村公共卫生安全管理责任、强化安全生产安全管理责任、强化防灾减灾救灾安全管理责任、强化应急救援安全管理责任、强化应急广播安全管理责任、强化食品安全管理责任、强化药品安全管理责任、强化交通安全管理责任、强化消防等安全管理责任的合取，第二项为地方各级人民政府与健全农村社会治安防控体系的合取，第三项为地方各级人民政府与13项任一的合取，第四项为地方各级人民政府与强化消防等安全管理责任的合取；公共卫生、安全生产、防灾减灾救灾、应急救援、应急广播、食品、药品、交通、消防等安全管理责任列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为地方各级人民政府", "是否健全农村社会治安防控体系", "是否加强农村警务工作", "是否推动平安乡村建设", "是否健全农村公共安全体系", "是否强化农村公共卫生安全管理责任", "是否强化安全生产安全管理责任", "是否强化防灾减灾救灾安全管理责任", "是否强化应急救援安全管理责任", "是否强化应急广播安全管理责任", "是否强化食品安全管理责任", "是否强化药品安全管理责任", "是否强化交通安全管理责任", "是否强化消防等安全管理责任"] },
   fun subject ruralPublicSecuritySystem ruralPolicing safeCountryside ruralPublicSafetySystem publicHealthSafetyResponsibility workSafetyResponsibility disasterPreventionSafetyResponsibility emergencyRescueSafetyResponsibility emergencyBroadcastSafetyResponsibility foodSafetyResponsibility drugSafetyResponsibility transportSafetyResponsibility fireAndOtherSafetyResponsibility => ⟨(((((((((((((subject.and ruralPublicSecuritySystem).and ruralPolicing).and safeCountryside).and ruralPublicSafetySystem).and publicHealthSafetyResponsibility).and workSafetyResponsibility).and disasterPreventionSafetyResponsibility).and emergencyRescueSafetyResponsibility).and emergencyBroadcastSafetyResponsibility).and foodSafetyResponsibility).and drugSafetyResponsibility).and transportSafetyResponsibility).and fireAndOtherSafetyResponsibility), (subject.and ruralPublicSecuritySystem), (subject.and ((((((((((((ruralPublicSecuritySystem.or ruralPolicing).or safeCountryside).or ruralPublicSafetySystem).or publicHealthSafetyResponsibility).or workSafetyResponsibility).or disasterPreventionSafetyResponsibility).or emergencyRescueSafetyResponsibility).or emergencyBroadcastSafetyResponsibility).or foodSafetyResponsibility).or drugSafetyResponsibility).or transportSafetyResponsibility).or fireAndOtherSafetyResponsibility)), (subject.and fireAndOtherSafetyResponsibility)⟩⟩

theorem article49Paragraph1_established :
    article49Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article49Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article49Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article49Paragraph1_gates :
    (article49Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established).first = .negated ∧
    (article49Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established).third = .negated ∧
    (article49Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article49Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established).third = .undetermined ∧
    (article49Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established).first = .negated ∧
    (article49Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established).third = .established ∧
    (article49Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established).second = .negated ∧
    (article49Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article49Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).third = .established ∧
    (article49Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).second = .undetermined ∧
    article49Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article49Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article49Paragraph1.expected .established .established .established .established .established .established .established .negated .established .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article49Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article49Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article49Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article49Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide +kernel

theorem article49Paragraph1_characterization (subject : FactStatus) (ruralPublicSecuritySystem : FactStatus) (ruralPolicing : FactStatus) (safeCountryside : FactStatus) (ruralPublicSafetySystem : FactStatus) (publicHealthSafetyResponsibility : FactStatus) (workSafetyResponsibility : FactStatus) (disasterPreventionSafetyResponsibility : FactStatus) (emergencyRescueSafetyResponsibility : FactStatus) (emergencyBroadcastSafetyResponsibility : FactStatus) (foodSafetyResponsibility : FactStatus) (drugSafetyResponsibility : FactStatus) (transportSafetyResponsibility : FactStatus) (fireAndOtherSafetyResponsibility : FactStatus) :
    article49Paragraph1.expected subject ruralPublicSecuritySystem ruralPolicing safeCountryside ruralPublicSafetySystem publicHealthSafetyResponsibility workSafetyResponsibility disasterPreventionSafetyResponsibility emergencyRescueSafetyResponsibility emergencyBroadcastSafetyResponsibility foodSafetyResponsibility drugSafetyResponsibility transportSafetyResponsibility fireAndOtherSafetyResponsibility = ⟨(((((((((((((subject.and ruralPublicSecuritySystem).and ruralPolicing).and safeCountryside).and ruralPublicSafetySystem).and publicHealthSafetyResponsibility).and workSafetyResponsibility).and disasterPreventionSafetyResponsibility).and emergencyRescueSafetyResponsibility).and emergencyBroadcastSafetyResponsibility).and foodSafetyResponsibility).and drugSafetyResponsibility).and transportSafetyResponsibility).and fireAndOtherSafetyResponsibility), (subject.and ruralPublicSecuritySystem), (subject.and (((((((((((((ruralPublicSecuritySystem.or ruralPolicing).or safeCountryside).or ruralPublicSafetySystem).or publicHealthSafetyResponsibility).or workSafetyResponsibility).or disasterPreventionSafetyResponsibility).or emergencyRescueSafetyResponsibility).or emergencyBroadcastSafetyResponsibility).or foodSafetyResponsibility).or drugSafetyResponsibility).or transportSafetyResponsibility).or fireAndOtherSafetyResponsibility))), (subject.and fireAndOtherSafetyResponsibility)⟩ :=
  rfl

@[legal_model] def article50Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGovernanceIntegrationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 50, "1"⟩, "各级人民政府应当协同推进乡村振兴战略和新型城镇化战略的实施，整体筹划城镇和乡村发展，科学有序统筹安排生态、农业、城镇等功能空间，优化城乡产业发展、基础设施、公共服务设施等布局，逐步健全全民覆盖、普惠共享、城乡一体的基本公共服务体系，加快县域城乡融合发展，促进农业高质高效、乡村宜居宜业、农民富裕富足。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当协同推进乡村振兴战略和新型城镇化战略的实施，整体筹划城镇和乡村发展，科学有序统筹安排生态、农业、城镇等功能空间，优化城乡产业发展、基础设施、公共服务设施等布局，逐步健全全民覆盖、普惠共享、城乡一体的基本公共服务体系，加快县域城乡融合发展，促进农业高质高效、乡村宜居宜业、农民富裕富足。"
     scopeNote := "只核第50条第1款：第一项为各级人民政府与协同推进乡村振兴战略的实施、协同推进新型城镇化战略的实施、整体筹划城镇和乡村发展、科学有序统筹安排生态功能空间、科学有序统筹安排农业功能空间、科学有序统筹安排城镇等功能空间、优化城乡产业发展布局、优化基础设施布局、优化公共服务设施等布局、逐步健全全民覆盖的基本公共服务体系、逐步健全普惠共享的基本公共服务体系、逐步健全城乡一体的基本公共服务体系、加快县域城乡融合发展、促进农业高质高效、促进乡村宜居宜业、促进农民富裕富足的合取，第二项为各级人民政府与协同推进乡村振兴战略的实施的合取，第三项为各级人民政府与16项任一的合取，第四项为各级人民政府与促进农民富裕富足的合取；生态、农业、城镇等功能空间与产业发展、基础设施、公共服务设施等布局列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否协同推进乡村振兴战略的实施", "是否协同推进新型城镇化战略的实施", "是否整体筹划城镇和乡村发展", "是否科学有序统筹安排生态功能空间", "是否科学有序统筹安排农业功能空间", "是否科学有序统筹安排城镇等功能空间", "是否优化城乡产业发展布局", "是否优化基础设施布局", "是否优化公共服务设施等布局", "是否逐步健全全民覆盖的基本公共服务体系", "是否逐步健全普惠共享的基本公共服务体系", "是否逐步健全城乡一体的基本公共服务体系", "是否加快县域城乡融合发展", "是否促进农业高质高效", "是否促进乡村宜居宜业", "是否促进农民富裕富足"] },
   fun subject coordinateRuralRevitalizationStrategy coordinateNewUrbanizationStrategy overallUrbanRuralDevelopmentPlanning ecologicalFunctionSpace agriculturalFunctionSpace urbanAndOtherFunctionSpace urbanRuralIndustryLayout infrastructureLayout publicServiceFacilityLayout universalBasicPublicServices inclusiveSharedBasicPublicServices integratedUrbanRuralBasicPublicServices countyUrbanRuralIntegration highQualityEfficientAgriculture livableWorkableCountryside prosperousFarmers => ⟨((((((((((((((((subject.and coordinateRuralRevitalizationStrategy).and coordinateNewUrbanizationStrategy).and overallUrbanRuralDevelopmentPlanning).and ecologicalFunctionSpace).and agriculturalFunctionSpace).and urbanAndOtherFunctionSpace).and urbanRuralIndustryLayout).and infrastructureLayout).and publicServiceFacilityLayout).and universalBasicPublicServices).and inclusiveSharedBasicPublicServices).and integratedUrbanRuralBasicPublicServices).and countyUrbanRuralIntegration).and highQualityEfficientAgriculture).and livableWorkableCountryside).and prosperousFarmers), (subject.and coordinateRuralRevitalizationStrategy), (subject.and (((((((((((((((coordinateRuralRevitalizationStrategy.or coordinateNewUrbanizationStrategy).or overallUrbanRuralDevelopmentPlanning).or ecologicalFunctionSpace).or agriculturalFunctionSpace).or urbanAndOtherFunctionSpace).or urbanRuralIndustryLayout).or infrastructureLayout).or publicServiceFacilityLayout).or universalBasicPublicServices).or inclusiveSharedBasicPublicServices).or integratedUrbanRuralBasicPublicServices).or countyUrbanRuralIntegration).or highQualityEfficientAgriculture).or livableWorkableCountryside).or prosperousFarmers)), (subject.and prosperousFarmers)⟩⟩

theorem article50Paragraph1_established :
    article50Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article50Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article50Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article50Paragraph1_gates :
    (article50Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).first = .negated ∧
    (article50Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).third = .negated ∧
    (article50Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article50Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).third = .undetermined ∧
    (article50Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).first = .negated ∧
    (article50Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).third = .established ∧
    (article50Paragraph1.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).second = .negated ∧
    (article50Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article50Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).third = .established ∧
    (article50Paragraph1.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).second = .undetermined ∧
    article50Paragraph1.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article50Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article50Paragraph1.expected .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article50Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article50Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article50Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article50Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide +kernel

theorem article50Paragraph1_characterization (subject : FactStatus) (coordinateRuralRevitalizationStrategy : FactStatus) (coordinateNewUrbanizationStrategy : FactStatus) (overallUrbanRuralDevelopmentPlanning : FactStatus) (ecologicalFunctionSpace : FactStatus) (agriculturalFunctionSpace : FactStatus) (urbanAndOtherFunctionSpace : FactStatus) (urbanRuralIndustryLayout : FactStatus) (infrastructureLayout : FactStatus) (publicServiceFacilityLayout : FactStatus) (universalBasicPublicServices : FactStatus) (inclusiveSharedBasicPublicServices : FactStatus) (integratedUrbanRuralBasicPublicServices : FactStatus) (countyUrbanRuralIntegration : FactStatus) (highQualityEfficientAgriculture : FactStatus) (livableWorkableCountryside : FactStatus) (prosperousFarmers : FactStatus) :
    article50Paragraph1.expected subject coordinateRuralRevitalizationStrategy coordinateNewUrbanizationStrategy overallUrbanRuralDevelopmentPlanning ecologicalFunctionSpace agriculturalFunctionSpace urbanAndOtherFunctionSpace urbanRuralIndustryLayout infrastructureLayout publicServiceFacilityLayout universalBasicPublicServices inclusiveSharedBasicPublicServices integratedUrbanRuralBasicPublicServices countyUrbanRuralIntegration highQualityEfficientAgriculture livableWorkableCountryside prosperousFarmers = ⟨((((((((((((((((subject.and coordinateRuralRevitalizationStrategy).and coordinateNewUrbanizationStrategy).and overallUrbanRuralDevelopmentPlanning).and ecologicalFunctionSpace).and agriculturalFunctionSpace).and urbanAndOtherFunctionSpace).and urbanRuralIndustryLayout).and infrastructureLayout).and publicServiceFacilityLayout).and universalBasicPublicServices).and inclusiveSharedBasicPublicServices).and integratedUrbanRuralBasicPublicServices).and countyUrbanRuralIntegration).and highQualityEfficientAgriculture).and livableWorkableCountryside).and prosperousFarmers), (subject.and coordinateRuralRevitalizationStrategy), (subject.and ((((((((((((((((coordinateRuralRevitalizationStrategy.or coordinateNewUrbanizationStrategy).or overallUrbanRuralDevelopmentPlanning).or ecologicalFunctionSpace).or agriculturalFunctionSpace).or urbanAndOtherFunctionSpace).or urbanRuralIndustryLayout).or infrastructureLayout).or publicServiceFacilityLayout).or universalBasicPublicServices).or inclusiveSharedBasicPublicServices).or integratedUrbanRuralBasicPublicServices).or countyUrbanRuralIntegration).or highQualityEfficientAgriculture).or livableWorkableCountryside).or prosperousFarmers))), (subject.and prosperousFarmers)⟩ :=
  rfl

@[legal_model] def article52Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGovernanceIntegrationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 52, "1"⟩, "县级以上地方人民政府应当统筹规划、建设、管护城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施，推动城乡基础设施互联互通，保障乡村发展能源需求，保障农村饮用水安全，满足农民生产生活需要。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府应当统筹规划、建设、管护城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施，推动城乡基础设施互联互通，保障乡村发展能源需求，保障农村饮用水安全，满足农民生产生活需要。"
     scopeNote := "只核第52条第1款：第一项为县级以上地方人民政府与统筹规划城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施、统筹建设城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施、统筹管护城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施、推动城乡基础设施互联互通、保障乡村发展能源需求、保障农村饮用水安全、满足农民生产生活需要的合取，第二项为县级以上地方人民政府与统筹规划城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施的合取，第三项为县级以上地方人民政府与7项任一的合取，第四项为县级以上地方人民政府与满足农民生产生活需要的合取；城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为县级以上地方人民政府", "是否统筹规划城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施", "是否统筹建设城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施", "是否统筹管护城乡道路以及垃圾污水处理、供水供电供气、物流、客运、信息通信、广播电视、消防、防灾减灾等公共基础设施和新型基础设施", "是否推动城乡基础设施互联互通", "是否保障乡村发展能源需求", "是否保障农村饮用水安全", "是否满足农民生产生活需要"] },
   fun subject planUrbanRuralInfrastructure buildUrbanRuralInfrastructure maintainUrbanRuralInfrastructure infrastructureInterconnection ruralEnergyNeeds ruralDrinkingWaterSafety farmersProductionLivingNeeds => ⟨(((((((subject.and planUrbanRuralInfrastructure).and buildUrbanRuralInfrastructure).and maintainUrbanRuralInfrastructure).and infrastructureInterconnection).and ruralEnergyNeeds).and ruralDrinkingWaterSafety).and farmersProductionLivingNeeds), (subject.and planUrbanRuralInfrastructure), (subject.and ((((((planUrbanRuralInfrastructure.or buildUrbanRuralInfrastructure).or maintainUrbanRuralInfrastructure).or infrastructureInterconnection).or ruralEnergyNeeds).or ruralDrinkingWaterSafety).or farmersProductionLivingNeeds)), (subject.and farmersProductionLivingNeeds)⟩⟩

theorem article52Paragraph1_established :
    article52Paragraph1.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article52Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article52Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article52Paragraph1_gates :
    (article52Paragraph1.expected .negated .established .established .established .established .established .established .established).first = .negated ∧
    (article52Paragraph1.expected .negated .established .established .established .established .established .established .established).third = .negated ∧
    (article52Paragraph1.expected .undetermined .established .established .established .established .established .established .established).first = .undetermined ∧
    (article52Paragraph1.expected .undetermined .established .established .established .established .established .established .established).third = .undetermined ∧
    (article52Paragraph1.expected .established .negated .established .established .established .established .established .established).first = .negated ∧
    (article52Paragraph1.expected .established .negated .established .established .established .established .established .established).third = .established ∧
    (article52Paragraph1.expected .established .negated .established .established .established .established .established .established).second = .negated ∧
    (article52Paragraph1.expected .established .undetermined .established .established .established .established .established .established).first = .undetermined ∧
    (article52Paragraph1.expected .established .undetermined .established .established .established .established .established .established).third = .established ∧
    (article52Paragraph1.expected .established .undetermined .established .established .established .established .established .established).second = .undetermined ∧
    article52Paragraph1.expected .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article52Paragraph1.expected .undetermined .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article52Paragraph1.expected .established .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article52Paragraph1.expected .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article52Paragraph1.expected .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article52Paragraph1.expected .established .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article52Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide +kernel

theorem article52Paragraph1_characterization (subject : FactStatus) (planUrbanRuralInfrastructure : FactStatus) (buildUrbanRuralInfrastructure : FactStatus) (maintainUrbanRuralInfrastructure : FactStatus) (infrastructureInterconnection : FactStatus) (ruralEnergyNeeds : FactStatus) (ruralDrinkingWaterSafety : FactStatus) (farmersProductionLivingNeeds : FactStatus) :
    article52Paragraph1.expected subject planUrbanRuralInfrastructure buildUrbanRuralInfrastructure maintainUrbanRuralInfrastructure infrastructureInterconnection ruralEnergyNeeds ruralDrinkingWaterSafety farmersProductionLivingNeeds = ⟨(((((((subject.and planUrbanRuralInfrastructure).and buildUrbanRuralInfrastructure).and maintainUrbanRuralInfrastructure).and infrastructureInterconnection).and ruralEnergyNeeds).and ruralDrinkingWaterSafety).and farmersProductionLivingNeeds), (subject.and planUrbanRuralInfrastructure), (subject.and (((((((planUrbanRuralInfrastructure.or buildUrbanRuralInfrastructure).or maintainUrbanRuralInfrastructure).or infrastructureInterconnection).or ruralEnergyNeeds).or ruralDrinkingWaterSafety).or farmersProductionLivingNeeds))), (subject.and farmersProductionLivingNeeds)⟩ :=
  rfl

@[legal_model] def article53Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGovernanceIntegrationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 53, "1"⟩, "国家发展农村社会事业，促进公共教育、医疗卫生、社会保障等资源向农村倾斜，提升乡村基本公共服务水平，推进城乡基本公共服务均等化。"⟩
     methods := [.literal]
     conclusion := "国家发展农村社会事业，促进公共教育、医疗卫生、社会保障等资源向农村倾斜，提升乡村基本公共服务水平，推进城乡基本公共服务均等化。"
     scopeNote := "只核第53条第1款：第一项为国家与发展农村社会事业、促进公共教育资源向农村倾斜、促进医疗卫生资源向农村倾斜、促进社会保障等资源向农村倾斜、提升乡村基本公共服务水平、推进城乡基本公共服务均等化的合取，第二项为国家与发展农村社会事业的合取，第三项为国家与6项任一的合取，第四项为国家与推进城乡基本公共服务均等化的合取；公共教育、医疗卫生、社会保障等资源列举不穷尽；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否发展农村社会事业", "是否促进公共教育资源向农村倾斜", "是否促进医疗卫生资源向农村倾斜", "是否促进社会保障等资源向农村倾斜", "是否提升乡村基本公共服务水平", "是否推进城乡基本公共服务均等化"] },
   fun subject developRuralSocialUndertakings publicEducationResourcesToRuralAreas medicalHealthResourcesToRuralAreas socialSecurityAndOtherResourcesToRuralAreas raiseRuralBasicPublicServiceLevel equalizeUrbanRuralBasicPublicServices => ⟨((((((subject.and developRuralSocialUndertakings).and publicEducationResourcesToRuralAreas).and medicalHealthResourcesToRuralAreas).and socialSecurityAndOtherResourcesToRuralAreas).and raiseRuralBasicPublicServiceLevel).and equalizeUrbanRuralBasicPublicServices), (subject.and developRuralSocialUndertakings), (subject.and (((((developRuralSocialUndertakings.or publicEducationResourcesToRuralAreas).or medicalHealthResourcesToRuralAreas).or socialSecurityAndOtherResourcesToRuralAreas).or raiseRuralBasicPublicServiceLevel).or equalizeUrbanRuralBasicPublicServices)), (subject.and equalizeUrbanRuralBasicPublicServices)⟩⟩

theorem article53Paragraph1_established :
    article53Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article53Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article53Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article53Paragraph1_gates :
    (article53Paragraph1.expected .negated .established .established .established .established .established .established).first = .negated ∧
    (article53Paragraph1.expected .negated .established .established .established .established .established .established).third = .negated ∧
    (article53Paragraph1.expected .undetermined .established .established .established .established .established .established).first = .undetermined ∧
    (article53Paragraph1.expected .undetermined .established .established .established .established .established .established).third = .undetermined ∧
    (article53Paragraph1.expected .established .negated .established .established .established .established .established).first = .negated ∧
    (article53Paragraph1.expected .established .negated .established .established .established .established .established).third = .established ∧
    (article53Paragraph1.expected .established .negated .established .established .established .established .established).second = .negated ∧
    (article53Paragraph1.expected .established .undetermined .established .established .established .established .established).first = .undetermined ∧
    (article53Paragraph1.expected .established .undetermined .established .established .established .established .established).third = .established ∧
    (article53Paragraph1.expected .established .undetermined .established .established .established .established .established).second = .undetermined ∧
    article53Paragraph1.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article53Paragraph1.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article53Paragraph1.expected .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article53Paragraph1.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article53Paragraph1.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article53Paragraph1.expected .established .established .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article53Paragraph1.expected .established .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide +kernel

theorem article53Paragraph1_characterization (subject : FactStatus) (developRuralSocialUndertakings : FactStatus) (publicEducationResourcesToRuralAreas : FactStatus) (medicalHealthResourcesToRuralAreas : FactStatus) (socialSecurityAndOtherResourcesToRuralAreas : FactStatus) (raiseRuralBasicPublicServiceLevel : FactStatus) (equalizeUrbanRuralBasicPublicServices : FactStatus) :
    article53Paragraph1.expected subject developRuralSocialUndertakings publicEducationResourcesToRuralAreas medicalHealthResourcesToRuralAreas socialSecurityAndOtherResourcesToRuralAreas raiseRuralBasicPublicServiceLevel equalizeUrbanRuralBasicPublicServices = ⟨((((((subject.and developRuralSocialUndertakings).and publicEducationResourcesToRuralAreas).and medicalHealthResourcesToRuralAreas).and socialSecurityAndOtherResourcesToRuralAreas).and raiseRuralBasicPublicServiceLevel).and equalizeUrbanRuralBasicPublicServices), (subject.and developRuralSocialUndertakings), (subject.and ((((((developRuralSocialUndertakings.or publicEducationResourcesToRuralAreas).or medicalHealthResourcesToRuralAreas).or socialSecurityAndOtherResourcesToRuralAreas).or raiseRuralBasicPublicServiceLevel).or equalizeUrbanRuralBasicPublicServices))), (subject.and equalizeUrbanRuralBasicPublicServices)⟩ :=
  rfl

@[legal_model] def article53Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationGovernanceIntegrationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 53, "2"⟩, "国家健全乡村便民服务体系，提升乡村公共服务数字化智能化水平，支持完善村级综合服务设施和综合信息平台，培育服务机构和服务类社会组织，完善服务运行机制，促进公共服务与自我服务有效衔接，增强生产生活服务功能。"⟩
     methods := [.literal]
     conclusion := "国家健全乡村便民服务体系，提升乡村公共服务数字化智能化水平，支持完善村级综合服务设施和综合信息平台，培育服务机构和服务类社会组织，完善服务运行机制，促进公共服务与自我服务有效衔接，增强生产生活服务功能。"
     scopeNote := "只核第53条第2款：第一项为国家与健全乡村便民服务体系、提升乡村公共服务数字化水平、提升乡村公共服务智能化水平、支持完善村级综合服务设施、支持完善综合信息平台、培育服务机构、培育服务类社会组织、完善服务运行机制、促进公共服务与自我服务有效衔接、增强生产服务功能、增强生活服务功能的合取，第二项为国家与健全乡村便民服务体系的合取，第三项为国家与11项任一的合取，第四项为国家与增强生活服务功能的合取；主体类别为独立入参门控，完整四元组刻画与主体、首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否健全乡村便民服务体系", "是否提升乡村公共服务数字化水平", "是否提升乡村公共服务智能化水平", "是否支持完善村级综合服务设施", "是否支持完善综合信息平台", "是否培育服务机构", "是否培育服务类社会组织", "是否完善服务运行机制", "是否促进公共服务与自我服务有效衔接", "是否增强生产服务功能", "是否增强生活服务功能"] },
   fun subject ruralConvenientServiceSystem digitalRuralPublicServices intelligentRuralPublicServices villageComprehensiveServiceFacilities comprehensiveInformationPlatform cultivateServiceInstitutions cultivateServiceSocialOrganizations serviceOperationMechanism connectPublicAndSelfServices productionServiceFunction livingServiceFunction => ⟨(((((((((((subject.and ruralConvenientServiceSystem).and digitalRuralPublicServices).and intelligentRuralPublicServices).and villageComprehensiveServiceFacilities).and comprehensiveInformationPlatform).and cultivateServiceInstitutions).and cultivateServiceSocialOrganizations).and serviceOperationMechanism).and connectPublicAndSelfServices).and productionServiceFunction).and livingServiceFunction), (subject.and ruralConvenientServiceSystem), (subject.and ((((((((((ruralConvenientServiceSystem.or digitalRuralPublicServices).or intelligentRuralPublicServices).or villageComprehensiveServiceFacilities).or comprehensiveInformationPlatform).or cultivateServiceInstitutions).or cultivateServiceSocialOrganizations).or serviceOperationMechanism).or connectPublicAndSelfServices).or productionServiceFunction).or livingServiceFunction)), (subject.and livingServiceFunction)⟩⟩

theorem article53Paragraph2_established :
    article53Paragraph2.expected .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article53Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article53Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article53Paragraph2_gates :
    (article53Paragraph2.expected .negated .established .established .established .established .established .established .established .established .established .established .established).first = .negated ∧
    (article53Paragraph2.expected .negated .established .established .established .established .established .established .established .established .established .established .established).third = .negated ∧
    (article53Paragraph2.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article53Paragraph2.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established).third = .undetermined ∧
    (article53Paragraph2.expected .established .negated .established .established .established .established .established .established .established .established .established .established).first = .negated ∧
    (article53Paragraph2.expected .established .negated .established .established .established .established .established .established .established .established .established .established).third = .established ∧
    (article53Paragraph2.expected .established .negated .established .established .established .established .established .established .established .established .established .established).second = .negated ∧
    (article53Paragraph2.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established).first = .undetermined ∧
    (article53Paragraph2.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established).third = .established ∧
    (article53Paragraph2.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established).second = .undetermined ∧
    article53Paragraph2.expected .negated .established .established .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article53Paragraph2.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article53Paragraph2.expected .established .established .established .established .established .established .negated .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article53Paragraph2.expected .established .established .established .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article53Paragraph2.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article53Paragraph2.expected .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article53Paragraph2.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide +kernel

theorem article53Paragraph2_characterization (subject : FactStatus) (ruralConvenientServiceSystem : FactStatus) (digitalRuralPublicServices : FactStatus) (intelligentRuralPublicServices : FactStatus) (villageComprehensiveServiceFacilities : FactStatus) (comprehensiveInformationPlatform : FactStatus) (cultivateServiceInstitutions : FactStatus) (cultivateServiceSocialOrganizations : FactStatus) (serviceOperationMechanism : FactStatus) (connectPublicAndSelfServices : FactStatus) (productionServiceFunction : FactStatus) (livingServiceFunction : FactStatus) :
    article53Paragraph2.expected subject ruralConvenientServiceSystem digitalRuralPublicServices intelligentRuralPublicServices villageComprehensiveServiceFacilities comprehensiveInformationPlatform cultivateServiceInstitutions cultivateServiceSocialOrganizations serviceOperationMechanism connectPublicAndSelfServices productionServiceFunction livingServiceFunction = ⟨(((((((((((subject.and ruralConvenientServiceSystem).and digitalRuralPublicServices).and intelligentRuralPublicServices).and villageComprehensiveServiceFacilities).and comprehensiveInformationPlatform).and cultivateServiceInstitutions).and cultivateServiceSocialOrganizations).and serviceOperationMechanism).and connectPublicAndSelfServices).and productionServiceFunction).and livingServiceFunction), (subject.and ruralConvenientServiceSystem), (subject.and (((((((((((ruralConvenientServiceSystem.or digitalRuralPublicServices).or intelligentRuralPublicServices).or villageComprehensiveServiceFacilities).or comprehensiveInformationPlatform).or cultivateServiceInstitutions).or cultivateServiceSocialOrganizations).or serviceOperationMechanism).or connectPublicAndSelfServices).or productionServiceFunction).or livingServiceFunction))), (subject.and livingServiceFunction)⟩ :=
  rfl

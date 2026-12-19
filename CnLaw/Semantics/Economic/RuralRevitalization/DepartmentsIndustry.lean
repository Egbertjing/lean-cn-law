import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第10、11、12、13条 · 主管部门、宣传表彰、产业融合与农业保障

2021年4月29日通过并公布，2021年6月1日起施行文本
（版本键2021-04-29，与主干既有登记一致），全法共
74条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S060）。主干既有登记
第14、38、51、55、61、67、70、71条不触碰；开放
PR中仅第1、2、3、5、6、7、8、9条专题（#2985），
Issue中无乡村振兴促进法专题。本专题接续其未
覆盖的第10、11、12、13条。第74条施行条款按仓库
统一效力事件机制处理，本专题不另写本地日期
比较，待共享效力事件登记覆盖 cn_05_060 后绑定，
故不在本专题范围内。

本专题只核上述四条：第10条农业农村主管部门
与其他有关部门职责分工；第11条宣传参与与
表彰奖励；第12条集体产权与产业融合；第13条
农业布局保障与重要农产品保障战略。每项以
主体类别为独立入参门控，第10条两组入参指两个
不同对象而非同一主体兼具相斥身份，第一项为两组
机关整体履职、第二三项为主管部门单独履职、第四项
为其他有关部门单独履职；并列主体、行为与
处置逐项独立入参；合取与析取为强克莱尼语义，
任一析取分支确立时析取即确立，未定只在可能
影响结果时传播、不塌陷为否定、也不污染无关
结论。或者关系不建模为同时必然发生，等字
列举不穷尽。结论字段依次为第一至第四项职责
或者触发状态；否定只表示本条该项未触发，
不表示其他条文无相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.DepartmentsIndustry
open CnLaw CnLaw.Organization

/-- 主管部门、宣传表彰、产业融合与农业保障结论：第一至第四项职责或者触发状态。 -/
@[legal_model] structure RuralRevitalizationDepartmentsOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article10Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationDepartmentsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 10, "1"⟩, "国务院农业农村主管部门负责全国乡村振兴促进工作的统筹协调、宏观指导和监督检查；国务院其他有关部门在各自职责范围内负责有关的乡村振兴促进工作。"⟩
     methods := [.literal]
     conclusion := "国务院农业农村主管部门负责全国乡村振兴促进工作的统筹协调、宏观指导和监督检查；国务院其他有关部门在各自职责范围内负责有关的乡村振兴促进工作。"
     scopeNote := "只核第10条第1款：第一项为国务院农业农村主管部门负责全国统筹协调、宏观指导和监督检查与国务院其他有关部门在各自职责范围内负责有关工作的合取，第二项为国务院农业农村主管部门与统筹协调的合取，第三项为国务院农业农村主管部门与统筹协调、宏观指导、监督检查任一的合取，第四项为国务院其他有关部门与在各自职责范围内负责有关工作的合取；两组入参分别指农业农村主管部门这一机关与其他有关部门这一组机关、是两个不同对象而非同一主体兼具相斥身份，第一项为两组机关整体履职的合取、第二三项为农业农村主管部门单独履职、第四项为其他有关部门单独履职，主管部门独有与其他部门独有两种情形已在门控定理分别验证，职责范围认定为外部事实；完整四元组刻画与首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["所核机关是否为国务院农业农村主管部门（与下述其他有关部门为不同对象）", "是否负责全国乡村振兴促进工作的统筹协调", "是否负责全国乡村振兴促进工作的宏观指导", "是否负责全国乡村振兴促进工作的监督检查", "所核机关是否为国务院其他有关部门（与上述农业农村主管部门为不同对象）", "是否在各自职责范围内负责有关的乡村振兴促进工作"] },
   fun agricultureDepartment overallCoordination macroGuidance supervisionInspection otherDepartments withinOwnDuties => ⟨(((agricultureDepartment.and overallCoordination).and macroGuidance).and supervisionInspection).and (otherDepartments.and withinOwnDuties), agricultureDepartment.and overallCoordination, agricultureDepartment.and ((overallCoordination.or macroGuidance).or supervisionInspection), otherDepartments.and withinOwnDuties⟩⟩

theorem article10Paragraph1_established :
    article10Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article10Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article10Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article10Paragraph1_gates :
    (article10Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article10Paragraph1.expected .negated .negated .negated .negated .negated .negated).first = .negated ∧
    (article10Paragraph1.expected .established .established .established .established .established .established).first = .established ∧
    article10Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article10Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .established⟩ ∧
    article10Paragraph1.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article10Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article10Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article10Paragraph1.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article10Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article10Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article10Paragraph1.expected .established .established .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article10Paragraph1.expected .negated .negated .negated .negated .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article10Paragraph1.expected .established .established .established .established .negated .established = ⟨.negated, .established, .established, .negated⟩ := by
  decide

theorem article10Paragraph1_characterization (agricultureDepartment : FactStatus) (overallCoordination : FactStatus) (macroGuidance : FactStatus) (supervisionInspection : FactStatus) (otherDepartments : FactStatus) (withinOwnDuties : FactStatus) :
    article10Paragraph1.expected agricultureDepartment overallCoordination macroGuidance supervisionInspection otherDepartments withinOwnDuties = ⟨(((agricultureDepartment.and overallCoordination).and macroGuidance).and supervisionInspection).and (otherDepartments.and withinOwnDuties), agricultureDepartment.and overallCoordination, agricultureDepartment.and ((overallCoordination.or macroGuidance).or supervisionInspection), otherDepartments.and withinOwnDuties⟩ :=
  rfl


@[legal_model] def article10Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationDepartmentsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 10, "2"⟩, "县级以上地方人民政府农业农村主管部门负责本行政区域内乡村振兴促进工作的统筹协调、指导和监督检查；县级以上地方人民政府其他有关部门在各自职责范围内负责有关的乡村振兴促进工作。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府农业农村主管部门负责本行政区域内乡村振兴促进工作的统筹协调、指导和监督检查；县级以上地方人民政府其他有关部门在各自职责范围内负责有关的乡村振兴促进工作。"
     scopeNote := "只核第10条第2款：第一项为县级以上地方人民政府农业农村主管部门负责本行政区域内统筹协调、指导和监督检查与县级以上地方人民政府其他有关部门在各自职责范围内负责有关工作的合取，第二项为农业农村主管部门与统筹协调的合取，第三项为农业农村主管部门与统筹协调、指导、监督检查任一的合取，第四项为其他有关部门与在各自职责范围内负责有关工作的合取；两组入参分别指农业农村主管部门这一机关与其他有关部门这一组机关、是两个不同对象而非同一主体兼具相斥身份，第一项为两组机关整体履职的合取、第二三项为农业农村主管部门单独履职、第四项为其他有关部门单独履职，主管部门独有与其他部门独有两种情形已在门控定理分别验证，本行政区域与职责范围认定为外部事实；完整四元组刻画与首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["所核机关是否为县级以上地方人民政府农业农村主管部门（与下述其他有关部门为不同对象）", "是否负责本行政区域内乡村振兴促进工作的统筹协调", "是否负责本行政区域内乡村振兴促进工作的指导", "是否负责本行政区域内乡村振兴促进工作的监督检查", "所核机关是否为县级以上地方人民政府其他有关部门（与上述农业农村主管部门为不同对象）", "是否在各自职责范围内负责有关的乡村振兴促进工作"] },
   fun localAgricultureDepartment overallCoordination guidance supervisionInspection otherLocalDepartments withinOwnDuties => ⟨(((localAgricultureDepartment.and overallCoordination).and guidance).and supervisionInspection).and (otherLocalDepartments.and withinOwnDuties), localAgricultureDepartment.and overallCoordination, localAgricultureDepartment.and ((overallCoordination.or guidance).or supervisionInspection), otherLocalDepartments.and withinOwnDuties⟩⟩

theorem article10Paragraph2_established :
    article10Paragraph2.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article10Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article10Paragraph2.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article10Paragraph2_gates :
    (article10Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article10Paragraph2.expected .negated .negated .negated .negated .negated .negated).first = .negated ∧
    (article10Paragraph2.expected .established .established .established .established .established .established).first = .established ∧
    article10Paragraph2.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article10Paragraph2.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .established⟩ ∧
    article10Paragraph2.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article10Paragraph2.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article10Paragraph2.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article10Paragraph2.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article10Paragraph2.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article10Paragraph2.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article10Paragraph2.expected .established .established .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article10Paragraph2.expected .negated .negated .negated .negated .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article10Paragraph2.expected .established .established .established .established .negated .established = ⟨.negated, .established, .established, .negated⟩ := by
  decide

theorem article10Paragraph2_characterization (localAgricultureDepartment : FactStatus) (overallCoordination : FactStatus) (guidance : FactStatus) (supervisionInspection : FactStatus) (otherLocalDepartments : FactStatus) (withinOwnDuties : FactStatus) :
    article10Paragraph2.expected localAgricultureDepartment overallCoordination guidance supervisionInspection otherLocalDepartments withinOwnDuties = ⟨(((localAgricultureDepartment.and overallCoordination).and guidance).and supervisionInspection).and (otherLocalDepartments.and withinOwnDuties), localAgricultureDepartment.and overallCoordination, localAgricultureDepartment.and ((overallCoordination.or guidance).or supervisionInspection), otherLocalDepartments.and withinOwnDuties⟩ :=
  rfl


@[legal_model] def article11Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → RuralRevitalizationDepartmentsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 11, "1"⟩, "各级人民政府及其有关部门应当采取多种形式，广泛宣传乡村振兴促进相关法律法规和政策，鼓励、支持人民团体、社会组织、企事业单位等社会各方面参与乡村振兴促进相关活动。"⟩
     methods := [.literal]
     conclusion := "各级人民政府及其有关部门应当采取多种形式，广泛宣传乡村振兴促进相关法律法规和政策，鼓励、支持人民团体、社会组织、企事业单位等社会各方面参与乡村振兴促进相关活动。"
     scopeNote := "只核第11条第1款：第一项为各级人民政府及其有关部门与采取多种形式广泛宣传相关法律法规和政策、鼓励支持人民团体社会组织企事业单位等社会各方面参与相关活动的合取，第二项为各级人民政府及其有关部门与广泛宣传的合取，第三项为各级人民政府及其有关部门与两项任一的合取，第四项为各级人民政府及其有关部门与鼓励支持参与的合取；等社会各方面列举不穷尽，主体类别为独立入参门控；完整四元组刻画与首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府及其有关部门", "是否采取多种形式广泛宣传乡村振兴促进相关法律法规和政策", "是否鼓励、支持人民团体、社会组织、企事业单位等社会各方面参与乡村振兴促进相关活动"] },
   fun governmentsAndDepartments publicity encourageParticipation => ⟨((governmentsAndDepartments.and publicity).and encourageParticipation), governmentsAndDepartments.and publicity, governmentsAndDepartments.and (publicity.or encourageParticipation), governmentsAndDepartments.and encourageParticipation⟩⟩

theorem article11Paragraph1_established :
    article11Paragraph1.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article11Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article11Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article11Paragraph1_gates :
    (article11Paragraph1.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article11Paragraph1.expected .negated .negated .negated).first = .negated ∧
    (article11Paragraph1.expected .established .established .established).first = .established ∧
    article11Paragraph1.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article11Paragraph1.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article11Paragraph1.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article11Paragraph1.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article11Paragraph1.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ := by
  decide

theorem article11Paragraph1_characterization (governmentsAndDepartments : FactStatus) (publicity : FactStatus) (encourageParticipation : FactStatus) :
    article11Paragraph1.expected governmentsAndDepartments publicity encourageParticipation = ⟨((governmentsAndDepartments.and publicity).and encourageParticipation), governmentsAndDepartments.and publicity, governmentsAndDepartments.and (publicity.or encourageParticipation), governmentsAndDepartments.and encourageParticipation⟩ :=
  rfl


@[legal_model] def article11Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationDepartmentsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 11, "2"⟩, "对在乡村振兴促进工作中作出显著成绩的单位和个人，按照国家有关规定给予表彰和奖励。"⟩
     methods := [.literal]
     conclusion := "对在乡村振兴促进工作中作出显著成绩的单位和个人，按照国家有关规定给予表彰和奖励。"
     scopeNote := "只核第11条第2款：第一项为作出显著成绩的单位和个人与按照国家有关规定给予表彰和奖励的合取，第二项为作出显著成绩与单位和个人的合取，第三项为作出显著成绩的单位和个人与表彰或者奖励任一的合取，第四项为按照国家有关规定与给予表彰和奖励的合取；显著成绩与国家有关规定认定为外部事实，表彰与奖励并列独立入参；完整四元组刻画与首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["是否在乡村振兴促进工作中作出显著成绩", "是否为单位和个人", "是否按照国家有关规定", "是否给予表彰", "是否给予奖励"] },
   fun outstandingAchievement unitOrIndividual perStateRegulations commendation reward => ⟨((((outstandingAchievement.and unitOrIndividual).and perStateRegulations).and commendation).and reward), outstandingAchievement.and unitOrIndividual, (outstandingAchievement.and unitOrIndividual).and (commendation.or reward), (perStateRegulations.and commendation).and reward⟩⟩

theorem article11Paragraph2_established :
    article11Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article11Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article11Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article11Paragraph2_gates :
    (article11Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article11Paragraph2.expected .negated .negated .negated .negated .negated).first = .negated ∧
    (article11Paragraph2.expected .established .established .established .established .established).first = .established ∧
    article11Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article11Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .established⟩ ∧
    article11Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .negated⟩ ∧
    article11Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article11Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article11Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article11Paragraph2.expected .established .established .negated .negated .negated = ⟨.negated, .established, .negated, .negated⟩ ∧
    article11Paragraph2.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article11Paragraph2_characterization (outstandingAchievement : FactStatus) (unitOrIndividual : FactStatus) (perStateRegulations : FactStatus) (commendation : FactStatus) (reward : FactStatus) :
    article11Paragraph2.expected outstandingAchievement unitOrIndividual perStateRegulations commendation reward = ⟨((((outstandingAchievement.and unitOrIndividual).and perStateRegulations).and commendation).and reward), outstandingAchievement.and unitOrIndividual, (outstandingAchievement.and unitOrIndividual).and (commendation.or reward), (perStateRegulations.and commendation).and reward⟩ :=
  rfl


@[legal_model] def article12Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationDepartmentsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 12, "1"⟩, "国家完善农村集体产权制度，增强农村集体所有制经济发展活力，促进集体资产保值增值，确保农民受益。"⟩
     methods := [.literal]
     conclusion := "国家完善农村集体产权制度，增强农村集体所有制经济发展活力，促进集体资产保值增值，确保农民受益。"
     scopeNote := "只核第12条第1款：第一项为国家与完善农村集体产权制度、增强农村集体所有制经济发展活力、促进集体资产保值增值、确保农民受益的合取，第二项为国家与完善农村集体产权制度的合取，第三项为国家与四项任一的合取，第四项为国家与确保农民受益的合取；主体类别为独立入参门控；完整四元组刻画与首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否完善农村集体产权制度", "是否增强农村集体所有制经济发展活力", "是否促进集体资产保值增值", "是否确保农民受益"] },
   fun state collectivePropertyRights collectiveEconomyVitality collectiveAssetsValue farmersBenefit => ⟨((((state.and collectivePropertyRights).and collectiveEconomyVitality).and collectiveAssetsValue).and farmersBenefit), state.and collectivePropertyRights, state.and (((collectivePropertyRights.or collectiveEconomyVitality).or collectiveAssetsValue).or farmersBenefit), state.and farmersBenefit⟩⟩

theorem article12Paragraph1_established :
    article12Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article12Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article12Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article12Paragraph1_gates :
    (article12Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article12Paragraph1.expected .negated .negated .negated .negated .negated).first = .negated ∧
    (article12Paragraph1.expected .established .established .established .established .established).first = .established ∧
    article12Paragraph1.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article12Paragraph1.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article12Paragraph1.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article12Paragraph1.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article12Paragraph1.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article12Paragraph1.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article12Paragraph1.expected .established .established .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article12Paragraph1.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article12Paragraph1_characterization (state : FactStatus) (collectivePropertyRights : FactStatus) (collectiveEconomyVitality : FactStatus) (collectiveAssetsValue : FactStatus) (farmersBenefit : FactStatus) :
    article12Paragraph1.expected state collectivePropertyRights collectiveEconomyVitality collectiveAssetsValue farmersBenefit = ⟨((((state.and collectivePropertyRights).and collectiveEconomyVitality).and collectiveAssetsValue).and farmersBenefit), state.and collectivePropertyRights, state.and (((collectivePropertyRights.or collectiveEconomyVitality).or collectiveAssetsValue).or farmersBenefit), state.and farmersBenefit⟩ :=
  rfl


@[legal_model] def article12Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationDepartmentsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 12, "2"⟩, "各级人民政府应当坚持以农民为主体，以乡村优势特色资源为依托，支持、促进农村一二三产业融合发展，推动建立现代农业产业体系、生产体系和经营体系，推进数字乡村建设，培育新产业、新业态、新模式和新型农业经营主体，促进小农户和现代农业发展有机衔接。"⟩
     methods := [.literal]
     conclusion := "各级人民政府应当坚持以农民为主体，以乡村优势特色资源为依托，支持、促进农村一二三产业融合发展，推动建立现代农业产业体系、生产体系和经营体系，推进数字乡村建设，培育新产业、新业态、新模式和新型农业经营主体，促进小农户和现代农业发展有机衔接。"
     scopeNote := "只核第12条第2款：第一项为各级人民政府与坚持以农民为主体、以乡村优势特色资源为依托、支持促进农村一二三产业融合发展、推动建立现代农业产业体系生产体系和经营体系、推进数字乡村建设、培育新产业新业态新模式和新型农业经营主体、促进小农户和现代农业发展有机衔接的合取，第二项为各级人民政府与坚持以农民为主体的合取，第三项为各级人民政府与七项任一的合取，第四项为各级人民政府与促进小农户和现代农业发展有机衔接的合取；主体类别为独立入参门控；完整四元组刻画与首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为各级人民政府", "是否坚持以农民为主体", "是否以乡村优势特色资源为依托", "是否支持、促进农村一二三产业融合发展", "是否推动建立现代农业产业体系、生产体系和经营体系", "是否推进数字乡村建设", "是否培育新产业、新业态、新模式和新型农业经营主体", "是否促进小农户和现代农业发展有机衔接"] },
   fun governments farmersAsMainBody advantageousResources industrialIntegration modernAgricultureSystems digitalVillage newBusinessForms smallFarmersLinkage => ⟨(((((((governments.and farmersAsMainBody).and advantageousResources).and industrialIntegration).and modernAgricultureSystems).and digitalVillage).and newBusinessForms).and smallFarmersLinkage), governments.and farmersAsMainBody, governments.and ((((((farmersAsMainBody.or advantageousResources).or industrialIntegration).or modernAgricultureSystems).or digitalVillage).or newBusinessForms).or smallFarmersLinkage), governments.and smallFarmersLinkage⟩⟩

theorem article12Paragraph2_established :
    article12Paragraph2.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article12Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article12Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article12Paragraph2_gates :
    (article12Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article12Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated ∧
    (article12Paragraph2.expected .established .established .established .established .established .established .established .established).first = .established ∧
    article12Paragraph2.expected .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article12Paragraph2.expected .undetermined .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article12Paragraph2.expected .established .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article12Paragraph2.expected .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article12Paragraph2.expected .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article12Paragraph2.expected .established .negated .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article12Paragraph2.expected .established .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article12Paragraph2.expected .established .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article12Paragraph2_characterization (governments : FactStatus) (farmersAsMainBody : FactStatus) (advantageousResources : FactStatus) (industrialIntegration : FactStatus) (modernAgricultureSystems : FactStatus) (digitalVillage : FactStatus) (newBusinessForms : FactStatus) (smallFarmersLinkage : FactStatus) :
    article12Paragraph2.expected governments farmersAsMainBody advantageousResources industrialIntegration modernAgricultureSystems digitalVillage newBusinessForms smallFarmersLinkage = ⟨(((((((governments.and farmersAsMainBody).and advantageousResources).and industrialIntegration).and modernAgricultureSystems).and digitalVillage).and newBusinessForms).and smallFarmersLinkage), governments.and farmersAsMainBody, governments.and ((((((farmersAsMainBody.or advantageousResources).or industrialIntegration).or modernAgricultureSystems).or digitalVillage).or newBusinessForms).or smallFarmersLinkage), governments.and smallFarmersLinkage⟩ :=
  rfl


@[legal_model] def article13Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationDepartmentsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 13, "1"⟩, "国家采取措施优化农业生产力布局，推进农业结构调整，发展优势特色产业，保障粮食和重要农产品有效供给和质量安全，推动品种培优、品质提升、品牌打造和标准化生产，推动农业对外开放，提高农业质量、效益和竞争力。"⟩
     methods := [.literal]
     conclusion := "国家采取措施优化农业生产力布局，推进农业结构调整，发展优势特色产业，保障粮食和重要农产品有效供给和质量安全，推动品种培优、品质提升、品牌打造和标准化生产，推动农业对外开放，提高农业质量、效益和竞争力。"
     scopeNote := "只核第13条第1款：第一项为国家与采取措施优化农业生产力布局推进农业结构调整发展优势特色产业、保障粮食和重要农产品有效供给和质量安全、推动品种培优品质提升品牌打造和标准化生产、推动农业对外开放、提高农业质量效益和竞争力的合取，第二项为国家与优化布局推进结构调整发展优势特色产业的合取，第三项为国家与五项任一的合取，第四项为国家与提高农业质量、效益和竞争力的合取；主体类别为独立入参门控；完整四元组刻画与首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否采取措施优化农业生产力布局、推进农业结构调整、发展优势特色产业", "是否保障粮食和重要农产品有效供给和质量安全", "是否推动品种培优、品质提升、品牌打造和标准化生产", "是否推动农业对外开放", "是否提高农业质量、效益和竞争力"] },
   fun state optimizeLayout supplyAndQualitySafety varietyQualityBrand agriculturalOpening qualityEfficiencyCompetitiveness => ⟨(((((state.and optimizeLayout).and supplyAndQualitySafety).and varietyQualityBrand).and agriculturalOpening).and qualityEfficiencyCompetitiveness), state.and optimizeLayout, state.and ((((optimizeLayout.or supplyAndQualitySafety).or varietyQualityBrand).or agriculturalOpening).or qualityEfficiencyCompetitiveness), state.and qualityEfficiencyCompetitiveness⟩⟩

theorem article13Paragraph1_established :
    article13Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article13Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article13Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article13Paragraph1_gates :
    (article13Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article13Paragraph1.expected .negated .negated .negated .negated .negated .negated).first = .negated ∧
    (article13Paragraph1.expected .established .established .established .established .established .established).first = .established ∧
    article13Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article13Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article13Paragraph1.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article13Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article13Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article13Paragraph1.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article13Paragraph1.expected .established .established .negated .negated .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article13Paragraph1.expected .established .negated .negated .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article13Paragraph1_characterization (state : FactStatus) (optimizeLayout : FactStatus) (supplyAndQualitySafety : FactStatus) (varietyQualityBrand : FactStatus) (agriculturalOpening : FactStatus) (qualityEfficiencyCompetitiveness : FactStatus) :
    article13Paragraph1.expected state optimizeLayout supplyAndQualitySafety varietyQualityBrand agriculturalOpening qualityEfficiencyCompetitiveness = ⟨(((((state.and optimizeLayout).and supplyAndQualitySafety).and varietyQualityBrand).and agriculturalOpening).and qualityEfficiencyCompetitiveness), state.and optimizeLayout, state.and ((((optimizeLayout.or supplyAndQualitySafety).or varietyQualityBrand).or agriculturalOpening).or qualityEfficiencyCompetitiveness), state.and qualityEfficiencyCompetitiveness⟩ :=
  rfl


@[legal_model] def article13Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RuralRevitalizationDepartmentsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 13, "2"⟩, "国家实行重要农产品保障战略，分品种明确保障目标，构建科学合理、安全高效的重要农产品供给保障体系。"⟩
     methods := [.literal]
     conclusion := "国家实行重要农产品保障战略，分品种明确保障目标，构建科学合理、安全高效的重要农产品供给保障体系。"
     scopeNote := "只核第13条第2款：第一项为国家与实行重要农产品保障战略、分品种明确保障目标、构建科学合理安全高效的重要农产品供给保障体系的合取，第二项为国家与实行重要农产品保障战略的合取，第三项为国家与三项任一的合取，第四项为国家与构建重要农产品供给保障体系的合取；主体类别为独立入参门控；完整四元组刻画与首项、中间项、末项及仅首项或仅末项成立的混合固定对照见刻画与门控定理。"
     externalFacts := ["主体是否为国家", "是否实行重要农产品保障战略", "是否分品种明确保障目标", "是否构建科学合理、安全高效的重要农产品供给保障体系"] },
   fun state productGuaranteeStrategy targetsByVariety supplyGuaranteeSystem => ⟨(((state.and productGuaranteeStrategy).and targetsByVariety).and supplyGuaranteeSystem), state.and productGuaranteeStrategy, state.and ((productGuaranteeStrategy.or targetsByVariety).or supplyGuaranteeSystem), state.and supplyGuaranteeSystem⟩⟩

theorem article13Paragraph2_established :
    article13Paragraph2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article13Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article13Paragraph2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article13Paragraph2_gates :
    (article13Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article13Paragraph2.expected .negated .negated .negated .negated).first = .negated ∧
    (article13Paragraph2.expected .established .established .established .established).first = .established ∧
    article13Paragraph2.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article13Paragraph2.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article13Paragraph2.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article13Paragraph2.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article13Paragraph2.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article13Paragraph2.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article13Paragraph2.expected .established .established .negated .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article13Paragraph2.expected .established .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article13Paragraph2_characterization (state : FactStatus) (productGuaranteeStrategy : FactStatus) (targetsByVariety : FactStatus) (supplyGuaranteeSystem : FactStatus) :
    article13Paragraph2.expected state productGuaranteeStrategy targetsByVariety supplyGuaranteeSystem = ⟨(((state.and productGuaranteeStrategy).and targetsByVariety).and supplyGuaranteeSystem), state.and productGuaranteeStrategy, state.and ((productGuaranteeStrategy.or targetsByVariety).or supplyGuaranteeSystem), state.and supplyGuaranteeSystem⟩ :=
  rfl


end CnLaw.Semantics.Economic.RuralRevitalization.DepartmentsIndustry

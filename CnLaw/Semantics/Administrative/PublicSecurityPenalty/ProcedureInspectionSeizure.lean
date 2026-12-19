import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第102至107条 · 处罚程序人身检查与生物样本、检查、扣押、鉴定与辨认

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条、第36至46条、第47至60条、第61至74条、
第75至89条与第90至95条、既有登记第27条、传唤
询问专题（第96至101、108至110条）与条号转致专题
不触碰；第109条起决定程序与传唤询问专题在第109、
110条重叠，故本专题改做其未覆盖的第102至107条。

本专题只核第四章处罚程序第102至107条：第102条
人身检查、提取或者采集生物样本的批准、禁止重复
与被侵害人同意；第103条场所、人身、物品检查及
检查证、立即检查与妇女身体检查；第104条检查
笔录；第105条扣押的范围与例外、清单、批准与
保管退还处理；第106条鉴定；第107条辨认与辨认
笔录。

第102至106条部分引文分属镜像规范层
多项规范、逐句子串拼合，第102条首句触发条件据
镜像条件字段入参，均在范围说明中写明、不编造
镜像外文字。并列主体、对象、情形与处置逐项独立
入参；合取与析取为强克莱尼语义，任一析取分支
确立时析取即确立，未定只在可能影响结果时传播、
不塌陷为否定、也不污染无关结论。结论字段依次为
第一至第四项处置触发状态，未设该处置者记为
否定；否定只表示本条该项处置未触发，不表示
其他条文无相应义务或者权利，见各模型范围说明。
满六个月以外部事实入参、不以天数近似。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.ProcedureInspectionSeizure
open CnLaw CnLaw.Organization

/-- 程序处置结论：第一至第四项处置触发状态；未设该处置者记为否定。 -/
@[legal_model] structure ProcedureOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article102 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 102, "1"⟩, "经公安机关办案部门负责人批准后进行。对已经提取、采集的信息或者样本，不得重复提取、采集。提取或者采集被侵害人的信息或者样本，应当征得被侵害人或者其监护人同意。"⟩
     methods := [.literal]
     conclusion := "为了查明案件事实，确定违反治安管理行为人、被侵害人的某些特征、伤害情况或者生理状态，需要对其人身进行检查，提取或者采集肖像、指纹信息和血液、尿液等生物样本的，经公安机关办案部门负责人批准后进行；对已经提取、采集的信息或者样本，不得重复提取、采集；提取或者采集被侵害人的信息或者样本，应当征得被侵害人或者其监护人同意。"
     scopeNote := "只核第102条三项处置：需要人身检查、提取或者采集与办案部门负责人批准合取为进行前提，批准未定时该项未定；已经提取、采集的信息或者样本不得重复提取、采集为独立禁止，不被批准状态污染；提取或者采集被侵害人信息或者样本时应当征得被侵害人或者其监护人同意为独立义务。引文三句分属镜像规范层三项规范、逐句子串拼合，首句触发条件据镜像条件字段入参、不编造镜像外文字；肖像、指纹信息与血液、尿液等生物样本的等字范围待法学复核。"
     externalFacts := ["是否为了查明案件事实、确定违反治安管理行为人或者被侵害人的某些特征、伤害情况或者生理状态而需要人身检查、提取或者采集肖像、指纹信息和血液、尿液等生物样本", "是否经公安机关办案部门负责人批准", "信息或者样本是否已经提取、采集", "是否提取或者采集被侵害人的信息或者样本"] },
   fun needMeasure approvedByDepartmentHead alreadyCollected victimMeasure => ⟨(needMeasure.and approvedByDepartmentHead), alreadyCollected, victimMeasure, .negated⟩⟩

theorem article102_established :
    article102.expected .established .undetermined .established .established = ⟨.undetermined, .established, .established, .negated⟩ ∧
    article102.expected .established .established .negated .negated = ⟨.established, .negated, .negated, .negated⟩ := by
  decide

theorem article102_gates :
    (article102.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article102.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article102_characterization (needMeasure : FactStatus) (approvedByDepartmentHead : FactStatus) (alreadyCollected : FactStatus) (victimMeasure : FactStatus) :
    (article102.expected needMeasure approvedByDepartmentHead alreadyCollected victimMeasure).first = (needMeasure.and approvedByDepartmentHead) ∧
    (article102.expected needMeasure approvedByDepartmentHead alreadyCollected victimMeasure).second = alreadyCollected ∧
    (article102.expected needMeasure approvedByDepartmentHead alreadyCollected victimMeasure).third = victimMeasure :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article103Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 103, "1"⟩, "公安机关对与违反治安管理行为有关的场所或者违反治安管理行为人的人身、物品可以进行检查。检查时，人民警察不得少于二人，并应当出示人民警察证。"⟩
     methods := [.literal]
     conclusion := "公安机关对与违反治安管理行为有关的场所或者违反治安管理行为人的人身、物品可以进行检查；检查时，人民警察不得少于二人，并应当出示人民警察证。"
     scopeNote := "只核第103条第1款：有关场所、违反治安管理行为人人身与物品逐项独立入参、任一确立即可以检查；检查时人民警察不得少于二人与出示人民警察证两项义务恒同状态，以正在检查为共同门控；人数下限为条文直写的二人，不另设人数计算。"
     externalFacts := ["检查对象是否为与违反治安管理行为有关的场所", "检查对象是否为违反治安管理行为人的人身", "检查对象是否为违反治安管理行为人的物品", "是否正在进行检查"] },
   fun relatedPlace violatorBody violatorItems checking => ⟨((relatedPlace.or violatorBody).or violatorItems), checking, checking, .negated⟩⟩

theorem article103Paragraph1_established :
    article103Paragraph1.expected .undetermined .undetermined .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article103Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ := by
  decide

theorem article103Paragraph1_gates :
    (article103Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article103Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article103Paragraph1_characterization (relatedPlace : FactStatus) (violatorBody : FactStatus) (violatorItems : FactStatus) (checking : FactStatus) :
    (article103Paragraph1.expected relatedPlace violatorBody violatorItems checking).first = ((relatedPlace.or violatorBody).or violatorItems) ∧
    (article103Paragraph1.expected relatedPlace violatorBody violatorItems checking).second = checking ∧
    (article103Paragraph1.expected relatedPlace violatorBody violatorItems checking).third = checking :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article103Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 103, "2"⟩, "对场所进行检查的，经县级以上人民政府公安机关负责人批准，使用检查证检查；对确有必要立即进行检查的，人民警察经出示人民警察证，可以当场检查，并应当全程同步录音录像。检查公民住所应当出示县级以上人民政府公安机关开具的检查证。"⟩
     methods := [.literal]
     conclusion := "对场所进行检查的，经县级以上人民政府公安机关负责人批准，使用检查证检查；对确有必要立即进行检查的，人民警察经出示人民警察证，可以当场检查，并应当全程同步录音录像；检查公民住所应当出示县级以上人民政府公安机关开具的检查证。"
     scopeNote := "只核第103条第2款四项处置：场所检查经县级以上人民政府公安机关负责人批准后使用检查证检查，批准未定时该项未定；确有必要立即检查与出示人民警察证合取为当场检查前提，全程同步录音录像义务与当场检查同门控；检查公民住所出示检查证为独立义务，不被立即检查例外污染；立即检查例外是否适用于公民住所待法学复核。"
     externalFacts := ["是否对场所进行检查", "是否经县级以上人民政府公安机关负责人批准", "是否确有必要立即进行检查", "人民警察是否出示人民警察证", "是否检查公民住所"] },
   fun placeCheck approvedByCountyHead urgentNecessary showedOfficerCertificate residenceCheck => ⟨(placeCheck.and approvedByCountyHead), (urgentNecessary.and showedOfficerCertificate), (urgentNecessary.and showedOfficerCertificate), residenceCheck⟩⟩

theorem article103Paragraph2_established :
    article103Paragraph2.expected .established .undetermined .established .established .established = ⟨.undetermined, .established, .established, .established⟩ ∧
    article103Paragraph2.expected .established .established .undetermined .established .negated = ⟨.established, .undetermined, .undetermined, .negated⟩ := by
  decide

theorem article103Paragraph2_gates :
    (article103Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article103Paragraph2.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article103Paragraph2_characterization (placeCheck : FactStatus) (approvedByCountyHead : FactStatus) (urgentNecessary : FactStatus) (showedOfficerCertificate : FactStatus) (residenceCheck : FactStatus) :
    (article103Paragraph2.expected placeCheck approvedByCountyHead urgentNecessary showedOfficerCertificate residenceCheck).first = (placeCheck.and approvedByCountyHead) ∧
    (article103Paragraph2.expected placeCheck approvedByCountyHead urgentNecessary showedOfficerCertificate residenceCheck).second = (urgentNecessary.and showedOfficerCertificate) ∧
    (article103Paragraph2.expected placeCheck approvedByCountyHead urgentNecessary showedOfficerCertificate residenceCheck).third = (urgentNecessary.and showedOfficerCertificate) ∧
    (article103Paragraph2.expected placeCheck approvedByCountyHead urgentNecessary showedOfficerCertificate residenceCheck).fourth = residenceCheck :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article103Paragraph3 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 103, "3"⟩, "检查妇女的身体，应当由女性工作人员或者医师进行。"⟩
     methods := [.literal]
     conclusion := "检查妇女的身体，应当由女性工作人员或者医师进行。"
     scopeNote := "只核第103条第3款执行主体要求：检查妇女身体确立时应当由女性工作人员或者医师进行，女性工作人员与医师为条文并列的适格执行者、不要求两者同时在场；未检查妇女身体时否定只表示本款未触发。"
     externalFacts := ["是否检查妇女的身体"] },
   fun womanBodyCheck => ⟨womanBodyCheck, .negated, .negated, .negated⟩⟩

theorem article103Paragraph3_established :
    article103Paragraph3.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article103Paragraph3.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article103Paragraph3_gates :
    (article103Paragraph3.expected .undetermined).first = .undetermined ∧
    (article103Paragraph3.expected .negated).first = .negated := by
  decide

theorem article103Paragraph3_characterization (womanBodyCheck : FactStatus) :
    (article103Paragraph3.expected womanBodyCheck).first = womanBodyCheck :=
  rfl

@[legal_model] def article104 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 104, "1"⟩, "检查的情况应当制作检查笔录，由检查人、被检查人和见证人签名、盖章或者按指印；被检查人不在场或者被检查人、见证人拒绝签名的，人民警察应当在笔录上注明。"⟩
     methods := [.literal]
     conclusion := "检查的情况应当制作检查笔录，由检查人、被检查人和见证人签名、盖章或者按指印；被检查人不在场或者被检查人、见证人拒绝签名的，人民警察应当在笔录上注明。"
     scopeNote := "只核第104条三项处置：制作检查笔录与检查人、被检查人和见证人签名、盖章或者按指印以已经检查为门控；被检查人不在场、被检查人拒绝签名与见证人拒绝签名逐项独立入参、任一确立即人民警察应当在笔录上注明；注明义务确立不当然否定其他在场人员的签名义务。引文两句分属镜像规范层两项规范、逐句子串拼合。"
     externalFacts := ["是否已经进行检查", "被检查人是否不在场", "被检查人是否拒绝签名", "见证人是否拒绝签名"] },
   fun inspectionConducted checkedPersonAbsent checkedPersonRefused witnessRefused => ⟨inspectionConducted, inspectionConducted, (inspectionConducted.and ((checkedPersonAbsent.or checkedPersonRefused).or witnessRefused)), .negated⟩⟩

theorem article104_established :
    article104.expected .established .undetermined .undetermined .established = ⟨.established, .established, .established, .negated⟩ ∧
    article104.expected .established .undetermined .undetermined .undetermined = ⟨.established, .established, .undetermined, .negated⟩ := by
  decide

theorem article104_gates :
    (article104.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article104.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article104_characterization (inspectionConducted : FactStatus) (checkedPersonAbsent : FactStatus) (checkedPersonRefused : FactStatus) (witnessRefused : FactStatus) :
    (article104.expected inspectionConducted checkedPersonAbsent checkedPersonRefused witnessRefused).first = inspectionConducted ∧
    (article104.expected inspectionConducted checkedPersonAbsent checkedPersonRefused witnessRefused).second = inspectionConducted ∧
    (article104.expected inspectionConducted checkedPersonAbsent checkedPersonRefused witnessRefused).third = (inspectionConducted.and ((checkedPersonAbsent.or checkedPersonRefused).or witnessRefused)) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article105Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 105, "1"⟩, "公安机关办理治安案件，对与案件有关的需要作为证据的物品，可以扣押；对被侵害人或者善意第三人合法占有的财产，不得扣押，应当予以登记，但是对其中与案件有关的必须鉴定的物品，可以扣押，鉴定后应当立即解除。对与案件无关的物品，不得扣押。"⟩
     methods := [.literal]
     conclusion := "公安机关办理治安案件，对与案件有关的需要作为证据的物品，可以扣押；对被侵害人或者善意第三人合法占有的财产，不得扣押，应当予以登记，但是对其中与案件有关的必须鉴定的物品，可以扣押；对与案件无关的物品，不得扣押。鉴定后立即解除另行核验。"
     scopeNote := "只核第105条第1款四项处置：与案件有关需要作为证据的物品可以扣押，被侵害人合法占有与善意第三人合法占有逐项独立入参、任一确立原则上不得扣押并应当登记；其中与案件有关必须鉴定的物品为例外、可以扣押，例外未定时不得扣押与登记两项均未定、不塌陷为否定；本模型四项输出不含鉴定后解除义务，鉴定后应当立即解除另由鉴定解除模型以实际扣押与鉴定完成为入参核验；与案件无关物品不得扣押为独立禁止。必须鉴定物品登记义务是否仍存待法学复核。"
     externalFacts := ["物品是否与案件有关且需要作为证据", "财产是否由被侵害人合法占有", "财产是否由善意第三人合法占有", "物品是否属于其中与案件有关必须鉴定的物品", "物品是否与案件无关"] },
   fun relatedEvidenceItem victimLawfulPossession goodFaithThirdLawfulPossession mustAppraiseRelatedItem unrelatedItem => ⟨((relatedEvidenceItem.and (victimLawfulPossession.or goodFaithThirdLawfulPossession).not).or mustAppraiseRelatedItem), ((victimLawfulPossession.or goodFaithThirdLawfulPossession).and mustAppraiseRelatedItem.not), ((victimLawfulPossession.or goodFaithThirdLawfulPossession).and mustAppraiseRelatedItem.not), unrelatedItem⟩⟩

theorem article105Paragraph1_established :
    article105Paragraph1.expected .established .established .undetermined .undetermined .negated = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article105Paragraph1.expected .established .established .negated .established .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article105Paragraph1.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .established⟩ := by
  decide

theorem article105Paragraph1_gates :
    (article105Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article105Paragraph1.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article105Paragraph1_characterization (relatedEvidenceItem : FactStatus) (victimLawfulPossession : FactStatus) (goodFaithThirdLawfulPossession : FactStatus) (mustAppraiseRelatedItem : FactStatus) (unrelatedItem : FactStatus) :
    (article105Paragraph1.expected relatedEvidenceItem victimLawfulPossession goodFaithThirdLawfulPossession mustAppraiseRelatedItem unrelatedItem).first = ((relatedEvidenceItem.and (victimLawfulPossession.or goodFaithThirdLawfulPossession).not).or mustAppraiseRelatedItem) ∧
    (article105Paragraph1.expected relatedEvidenceItem victimLawfulPossession goodFaithThirdLawfulPossession mustAppraiseRelatedItem unrelatedItem).second = ((victimLawfulPossession.or goodFaithThirdLawfulPossession).and mustAppraiseRelatedItem.not) ∧
    (article105Paragraph1.expected relatedEvidenceItem victimLawfulPossession goodFaithThirdLawfulPossession mustAppraiseRelatedItem unrelatedItem).third = ((victimLawfulPossession.or goodFaithThirdLawfulPossession).and mustAppraiseRelatedItem.not) ∧
    (article105Paragraph1.expected relatedEvidenceItem victimLawfulPossession goodFaithThirdLawfulPossession mustAppraiseRelatedItem unrelatedItem).fourth = unrelatedItem :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article105Paragraph1AppraisalRelease :
    LegalModel (FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 105, "1"⟩, "但是对其中与案件有关的必须鉴定的物品，可以扣押，鉴定后应当立即解除。"⟩
     methods := [.literal]
     conclusion := "其中与案件有关必须鉴定的物品已经扣押、鉴定完成的，应当立即解除扣押。"
     scopeNote := "只核第105条第1款鉴定后立即解除一项：物品属于其中与案件有关必须鉴定的物品、已经实际扣押、鉴定已经完成逐项独立入参、须同时确立；鉴定仍在进行时解除义务否定，鉴定完成未核时解除义务未定。第三款负责人认为不应当扣押的解除为不同触发、另行建模，不替代本项。立即的时限认定待法学复核。"
     externalFacts := ["物品是否属于其中与案件有关必须鉴定的物品", "物品是否已经实际扣押", "鉴定是否已经完成"] },
   fun mustAppraiseRelatedItem actuallySeized appraisalCompleted => ⟨((mustAppraiseRelatedItem.and actuallySeized).and appraisalCompleted), .negated, .negated, .negated⟩⟩

theorem article105Paragraph1AppraisalRelease_established :
    article105Paragraph1AppraisalRelease.expected .established .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article105Paragraph1AppraisalRelease.expected .established .established .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article105Paragraph1AppraisalRelease_gates :
    (article105Paragraph1AppraisalRelease.expected .established .established .undetermined).first = .undetermined ∧
    (article105Paragraph1AppraisalRelease.expected .established .negated .established).first = .negated ∧
    (article105Paragraph1AppraisalRelease.expected .negated .established .established).first = .negated := by
  decide

theorem article105Paragraph1AppraisalRelease_characterization (mustAppraiseRelatedItem : FactStatus) (actuallySeized : FactStatus) (appraisalCompleted : FactStatus) :
    (article105Paragraph1AppraisalRelease.expected mustAppraiseRelatedItem actuallySeized appraisalCompleted).first = ((mustAppraiseRelatedItem.and actuallySeized).and appraisalCompleted) :=
  rfl

@[legal_model] def article105Paragraph2 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 105, "2"⟩, "对扣押的物品，应当会同在场见证人和被扣押物品持有人查点清楚，当场开列清单一式二份，由调查人员、见证人和持有人签名或者盖章，一份交给持有人，另一份附卷备查。"⟩
     methods := [.literal]
     conclusion := "对扣押的物品，应当会同在场见证人和被扣押物品持有人查点清楚，当场开列清单一式二份，由调查人员、见证人和持有人签名或者盖章，一份交给持有人，另一份附卷备查。"
     scopeNote := "只核第105条第2款四项处置：会同在场见证人和持有人查点清楚、当场开列清单一式二份、调查人员见证人持有人签名或者盖章、清单一份交给持有人另一份附卷备查，均以物品已被扣押为共同门控、恒同状态；清单份数为条文直写的一式二份。"
     externalFacts := ["物品是否已被扣押"] },
   fun seizedItem => ⟨seizedItem, seizedItem, seizedItem, seizedItem⟩⟩

theorem article105Paragraph2_established :
    article105Paragraph2.expected .established = ⟨.established, .established, .established, .established⟩ ∧
    article105Paragraph2.expected .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ := by
  decide

theorem article105Paragraph2_gates :
    (article105Paragraph2.expected .undetermined).first = .undetermined ∧
    (article105Paragraph2.expected .negated).first = .negated := by
  decide

theorem article105Paragraph2_characterization (seizedItem : FactStatus) :
    (article105Paragraph2.expected seizedItem).first = seizedItem ∧
    (article105Paragraph2.expected seizedItem).second = seizedItem ∧
    (article105Paragraph2.expected seizedItem).third = seizedItem ∧
    (article105Paragraph2.expected seizedItem).fourth = seizedItem :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article105Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 105, "3"⟩, "实施扣押前应当报经公安机关负责人批准；因情况紧急或者物品价值不大，当场实施扣押的，人民警察应当及时向其所属公安机关负责人报告，并补办批准手续。公安机关负责人认为不应当扣押的，应当立即解除。当场实施扣押的，应当全程同步录音录像。"⟩
     methods := [.literal]
     conclusion := "实施扣押前应当报经公安机关负责人批准；因情况紧急或者物品价值不大，当场实施扣押的，人民警察应当及时向其所属公安机关负责人报告，并补办批准手续；公安机关负责人认为不应当扣押的，应当立即解除；当场实施扣押的，应当全程同步录音录像。"
     scopeNote := "只核第105条第3款四项处置：实施扣押前报经公安机关负责人批准为原则，因情况紧急或者物品价值不大当场实施扣押为例外、例外确立时事前批准项否定而及时报告并补办批准手续确立，情况紧急与物品价值不大逐项独立入参；公安机关负责人认为不应当扣押时应当立即解除为独立义务；当场实施扣押全程同步录音录像不以紧急或者价值不大为前提。及时的时限认定待法学复核。引文四句分属镜像规范层四项规范、逐句子串拼合。"
     externalFacts := ["是否拟实施扣押", "是否因情况紧急当场实施扣押", "是否因物品价值不大当场实施扣押", "是否当场实施扣押", "公安机关负责人是否认为不应当扣押"] },
   fun intendedSeizure emergency smallValue onSpotSeizure headDeemsImproper => ⟨(intendedSeizure.and ((emergency.or smallValue).and onSpotSeizure).not), (onSpotSeizure.and (emergency.or smallValue)), headDeemsImproper, onSpotSeizure⟩⟩

theorem article105Paragraph3_established :
    article105Paragraph3.expected .established .established .undetermined .established .undetermined = ⟨.negated, .established, .undetermined, .established⟩ ∧
    article105Paragraph3.expected .established .undetermined .undetermined .undetermined .negated = ⟨.undetermined, .undetermined, .negated, .undetermined⟩ ∧
    article105Paragraph3.expected .established .negated .negated .negated .established = ⟨.established, .negated, .established, .negated⟩ := by
  decide

theorem article105Paragraph3_gates :
    (article105Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article105Paragraph3.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article105Paragraph3_characterization (intendedSeizure : FactStatus) (emergency : FactStatus) (smallValue : FactStatus) (onSpotSeizure : FactStatus) (headDeemsImproper : FactStatus) :
    (article105Paragraph3.expected intendedSeizure emergency smallValue onSpotSeizure headDeemsImproper).first = (intendedSeizure.and ((emergency.or smallValue).and onSpotSeizure).not) ∧
    (article105Paragraph3.expected intendedSeizure emergency smallValue onSpotSeizure headDeemsImproper).second = (onSpotSeizure.and (emergency.or smallValue)) ∧
    (article105Paragraph3.expected intendedSeizure emergency smallValue onSpotSeizure headDeemsImproper).third = headDeemsImproper ∧
    (article105Paragraph3.expected intendedSeizure emergency smallValue onSpotSeizure headDeemsImproper).fourth = onSpotSeizure :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article105Paragraph4 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 105, "4"⟩, "对扣押的物品，应当妥善保管，不得挪作他用；对不宜长期保存的物品，按照有关规定处理。经查明与案件无关或者经核实属于被侵害人或者他人合法财产的，应当登记后立即退还；满六个月无人对该财产主张权利或者无法查清权利人的，应当公开拍卖或者按照国家有关规定处理，所得款项上缴国库。"⟩
     methods := [.literal]
     conclusion := "对扣押的物品，应当妥善保管，不得挪作他用；对不宜长期保存的物品，按照有关规定处理；经查明与案件无关或者经核实属于被侵害人或者他人合法财产的，应当登记后立即退还；满六个月无人对该财产主张权利或者无法查清权利人的，应当公开拍卖或者按照国家有关规定处理，所得款项上缴国库。"
     scopeNote := "只核第105条第4款四项处置：妥善保管不得挪作他用以物品已被扣押为门控，不宜长期保存物品按照有关规定处理另以不宜长期保存为条件；经查明与案件无关与经核实属于被侵害人或者他人合法财产逐项独立入参、任一确立即登记后立即退还；满六个月为外部事实入参、无人主张权利与无法查清权利人逐项独立入参、任一确立且满六个月确立时公开拍卖或者按照国家有关规定处理并上缴国库，六个月起算点待法学复核、不以天数近似。引文三句分属镜像规范层三项规范、逐句子串拼合。"
     externalFacts := ["物品是否已被扣押", "扣押物品是否不宜长期保存", "是否经查明与案件无关", "是否经核实属于被侵害人或者他人合法财产", "是否已满六个月", "是否无人对该财产主张权利", "是否无法查清权利人"] },
   fun seizedItem unsuitableForLongStorage unrelatedAfterCheck lawfulPropertyVerified sixMonthsElapsed noClaimant ownerUnknown => ⟨seizedItem, (seizedItem.and unsuitableForLongStorage), (unrelatedAfterCheck.or lawfulPropertyVerified), (sixMonthsElapsed.and (noClaimant.or ownerUnknown))⟩⟩

theorem article105Paragraph4_established :
    article105Paragraph4.expected .established .undetermined .undetermined .established .established .undetermined .established = ⟨.established, .undetermined, .established, .established⟩ ∧
    article105Paragraph4.expected .established .established .negated .negated .undetermined .undetermined .undetermined = ⟨.established, .established, .negated, .undetermined⟩ := by
  decide

theorem article105Paragraph4_gates :
    (article105Paragraph4.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article105Paragraph4.expected .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article105Paragraph4_characterization (seizedItem : FactStatus) (unsuitableForLongStorage : FactStatus) (unrelatedAfterCheck : FactStatus) (lawfulPropertyVerified : FactStatus) (sixMonthsElapsed : FactStatus) (noClaimant : FactStatus) (ownerUnknown : FactStatus) :
    (article105Paragraph4.expected seizedItem unsuitableForLongStorage unrelatedAfterCheck lawfulPropertyVerified sixMonthsElapsed noClaimant ownerUnknown).first = seizedItem ∧
    (article105Paragraph4.expected seizedItem unsuitableForLongStorage unrelatedAfterCheck lawfulPropertyVerified sixMonthsElapsed noClaimant ownerUnknown).second = (seizedItem.and unsuitableForLongStorage) ∧
    (article105Paragraph4.expected seizedItem unsuitableForLongStorage unrelatedAfterCheck lawfulPropertyVerified sixMonthsElapsed noClaimant ownerUnknown).third = (unrelatedAfterCheck.or lawfulPropertyVerified) ∧
    (article105Paragraph4.expected seizedItem unsuitableForLongStorage unrelatedAfterCheck lawfulPropertyVerified sixMonthsElapsed noClaimant ownerUnknown).fourth = (sixMonthsElapsed.and (noClaimant.or ownerUnknown)) :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article106 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 106, "1"⟩, "为了查明案情，需要解决案件中有争议的专门性问题的，应当指派或者聘请具有专门知识的人员进行鉴定；鉴定人鉴定后，应当写出鉴定意见，并且签名。"⟩
     methods := [.literal]
     conclusion := "为了查明案情，需要解决案件中有争议的专门性问题的，应当指派或者聘请具有专门知识的人员进行鉴定；鉴定人鉴定后，应当写出鉴定意见，并且签名。"
     scopeNote := "只核第106条两项处置：需要解决案件中有争议的专门性问题确立时应当指派或者聘请具有专门知识的人员进行鉴定，指派与聘请为条文并列方式、不要求两者同时采用；鉴定人鉴定后应当写出鉴定意见并且签名以已经鉴定为门控；专门性问题范围待法学复核。引文两句分属镜像规范层两项规范、逐句子串拼合。"
     externalFacts := ["是否为了查明案情需要解决案件中有争议的专门性问题", "鉴定人是否已经鉴定"] },
   fun needSpecialistIssue appraisalCompleted => ⟨needSpecialistIssue, appraisalCompleted, .negated, .negated⟩⟩

theorem article106_established :
    article106.expected .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article106.expected .undetermined .established = ⟨.undetermined, .established, .negated, .negated⟩ := by
  decide

theorem article106_gates :
    (article106.expected .undetermined .undetermined).first = .undetermined ∧
    (article106.expected .negated .negated).first = .negated := by
  decide

theorem article106_characterization (needSpecialistIssue : FactStatus) (appraisalCompleted : FactStatus) :
    (article106.expected needSpecialistIssue appraisalCompleted).first = needSpecialistIssue ∧
    (article106.expected needSpecialistIssue appraisalCompleted).second = appraisalCompleted :=
  ⟨rfl, rfl⟩

@[legal_model] def article107Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 107, "1"⟩, "为了查明案情，人民警察可以让违反治安管理行为人、被侵害人和其他证人对与违反治安管理行为有关的场所、物品进行辨认，也可以让被侵害人、其他证人对违反治安管理行为人进行辨认，或者让违反治安管理行为人对其他违反治安管理行为人进行辨认。"⟩
     methods := [.literal]
     conclusion := "为了查明案情，人民警察可以让违反治安管理行为人、被侵害人和其他证人对与违反治安管理行为有关的场所、物品进行辨认，也可以让被侵害人、其他证人对违反治安管理行为人进行辨认，或者让违反治安管理行为人对其他违反治安管理行为人进行辨认。"
     scopeNote := "只核第107条第1款三类辨认许可：违反治安管理行为人、被侵害人与其他证人对有关场所或者物品辨认，被侵害人或者其他证人对违反治安管理行为人辨认，违反治安管理行为人对其他违反治安管理行为人辨认，三类辨认人、辨认对象逐项独立入参并以为了查明案情为共同门控；第一类辨认人确立不当然推出第二类许可，须按条文列明的辨认人范围分别判定。"
     externalFacts := ["是否为了查明案情", "辨认人是否为违反治安管理行为人", "辨认人是否为被侵害人", "辨认人是否为其他证人", "辨认对象是否为与违反治安管理行为有关的场所", "辨认对象是否为与违反治安管理行为有关的物品", "辨认对象是否为违反治安管理行为人", "辨认对象是否为其他违反治安管理行为人"] },
   fun clarifyCase identifierViolator identifierVictim identifierWitness targetPlace targetItem targetViolator targetOtherViolator => ⟨(clarifyCase.and (((identifierViolator.or identifierVictim).or identifierWitness).and (targetPlace.or targetItem))), (clarifyCase.and ((identifierVictim.or identifierWitness).and targetViolator)), (clarifyCase.and (identifierViolator.and targetOtherViolator)), .negated⟩⟩

theorem article107Paragraph1_established :
    article107Paragraph1.expected .established .established .negated .negated .undetermined .established .established .established = ⟨.established, .negated, .established, .negated⟩ ∧
    article107Paragraph1.expected .established .negated .established .negated .established .undetermined .established .negated = ⟨.established, .established, .negated, .negated⟩ := by
  decide

theorem article107Paragraph1_gates :
    (article107Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article107Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article107Paragraph1_characterization (clarifyCase : FactStatus) (identifierViolator : FactStatus) (identifierVictim : FactStatus) (identifierWitness : FactStatus) (targetPlace : FactStatus) (targetItem : FactStatus) (targetViolator : FactStatus) (targetOtherViolator : FactStatus) :
    (article107Paragraph1.expected clarifyCase identifierViolator identifierVictim identifierWitness targetPlace targetItem targetViolator targetOtherViolator).first = (clarifyCase.and (((identifierViolator.or identifierVictim).or identifierWitness).and (targetPlace.or targetItem))) ∧
    (article107Paragraph1.expected clarifyCase identifierViolator identifierVictim identifierWitness targetPlace targetItem targetViolator targetOtherViolator).second = (clarifyCase.and ((identifierVictim.or identifierWitness).and targetViolator)) ∧
    (article107Paragraph1.expected clarifyCase identifierViolator identifierVictim identifierWitness targetPlace targetItem targetViolator targetOtherViolator).third = (clarifyCase.and (identifierViolator.and targetOtherViolator)) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article107Paragraph2 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 107, "2"⟩, "辨认应当制作辨认笔录，由人民警察和辨认人签名、盖章或者按指印。"⟩
     methods := [.literal]
     conclusion := "辨认应当制作辨认笔录，由人民警察和辨认人签名、盖章或者按指印。"
     scopeNote := "只核第107条第2款两项处置：制作辨认笔录与人民警察和辨认人签名、盖章或者按指印均以已经辨认为共同门控、恒同状态；未辨认时否定只表示本款未触发。"
     externalFacts := ["是否已经进行辨认"] },
   fun identificationConducted => ⟨identificationConducted, identificationConducted, .negated, .negated⟩⟩

theorem article107Paragraph2_established :
    article107Paragraph2.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article107Paragraph2.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ := by
  decide

theorem article107Paragraph2_gates :
    (article107Paragraph2.expected .undetermined).first = .undetermined ∧
    (article107Paragraph2.expected .negated).first = .negated := by
  decide

theorem article107Paragraph2_characterization (identificationConducted : FactStatus) :
    (article107Paragraph2.expected identificationConducted).first = identificationConducted ∧
    (article107Paragraph2.expected identificationConducted).second = identificationConducted :=
  ⟨rfl, rfl⟩

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第90至95条 · 处罚程序立案调查、证据、保密与回避

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条、第36至46条、第47至60条、第61至74条
与第75至89条、既有登记第27条、传唤询问专题
（第96条起）与条号转致专题不触碰；第96条起不在
本专题内。

本专题只核第四章处罚程序第90至95条：第90条
立案调查与告知说明理由；第91条调查依法进行、
严禁非法手段收集证据与非法证据不得作为处罚
根据；第92条收集调取证据权力、如实提供义务与
告知义务；第93条刑事案件等证据材料可以作为
治安案件证据使用；第94条保密义务；第95条回避
情形、要求回避权利与回避决定机关。

第95条第1款引文止于镜像规范层所载冒号，列举
情形据镜像条件字段逐项独立入参、不编造镜像外
文字，在范围说明中写明。并列来源、并列手段、
并列对象、并列主体与并列处置逐项独立入参；
合取与析取为强克莱尼语义，任一析取分支确立时
析取即确立，未定只在可能影响结果时传播、不
塌陷为否定、也不污染无关结论。结论字段依次为
第一至第四项处置触发状态，未设该处置者记为
否定；否定只表示本条该项处置未触发，不表示
其他条文无相应义务或者权利，见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.ProcedureInvestigationRecusal
open CnLaw CnLaw.Organization

/-- 程序处置结论：第一至第四项处置触发状态；未设该处置者记为否定。 -/
@[legal_model] structure ProcedureOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article90 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 90, "1"⟩, "公安机关对报案、控告、举报或者违反治安管理行为人主动投案，以及其他国家机关移送的违反治安管理案件，应当立即立案并进行调查；认为不属于违反治安管理行为的，应当告知报案人、控告人、举报人、投案人，并说明理由。"⟩
     methods := [.literal]
     conclusion := "报案、控告、举报、主动投案或者其他国家机关移送的违反治安管理案件，公安机关应当立即立案并进行调查；认为不属于违反治安管理行为的，应当告知报案人、控告人、举报人、投案人，并说明理由。"
     scopeNote := "只核第90条两项处置：五类案件来源逐项独立入参、任一确立即触发本条，来源确立而是否认为不属于违反治安管理行为未定时立案调查与告知说明理由两项均未定、不塌陷为否定；认为不属于确立时告知说明理由确立且立案调查否定，两项不能同立；来源均否定时两项否定只表示本条未触发、不表示其他条文无立案或者告知义务；「立即」的时限认定不在本模型内。"
     externalFacts := ["是否有报案", "是否有控告", "是否有举报", "违反治安管理行为人是否主动投案", "是否由其他国家机关移送违反治安管理案件", "公安机关是否认为不属于违反治安管理行为"] },
   fun report accusation tipOff surrender transfer notViolation => ⟨(((((report.or accusation).or tipOff).or surrender).or transfer).and notViolation.not), (((((report.or accusation).or tipOff).or surrender).or transfer).and notViolation), .negated, .negated⟩⟩

theorem article90_established :
    article90.expected .established .undetermined .undetermined .undetermined .undetermined .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article90.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article90_gates :
    (article90.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article90.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article90_characterization (report : FactStatus) (accusation : FactStatus) (tipOff : FactStatus) (surrender : FactStatus) (transfer : FactStatus) (notViolation : FactStatus) :
    (article90.expected report accusation tipOff surrender transfer notViolation).first = (((((report.or accusation).or tipOff).or surrender).or transfer).and notViolation.not) ∧
    (article90.expected report accusation tipOff surrender transfer notViolation).second = (((((report.or accusation).or tipOff).or surrender).or transfer).and notViolation) :=
  ⟨rfl, rfl⟩

@[legal_model] def article91Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 91, "1"⟩, "公安机关及其人民警察对治安案件的调查，应当依法进行。严禁刑讯逼供或者采用威胁、引诱、欺骗等非法手段收集证据。"⟩
     methods := [.literal]
     conclusion := "公安机关及其人民警察对治安案件的调查应当依法进行，严禁刑讯逼供或者采用威胁、引诱、欺骗等非法手段收集证据。"
     scopeNote := "只核第91条第1款：依法进行调查义务与严禁非法手段收集证据分列，刑讯逼供、威胁、引诱、欺骗与等非法手段逐项独立入参、任一确立即触发禁止；未在调查治安案件时两项否定只表示本款未触发；「等非法手段」完整范围待法学复核。"
     externalFacts := ["公安机关及其人民警察是否在调查治安案件", "是否刑讯逼供收集证据", "是否采用威胁手段收集证据", "是否采用引诱手段收集证据", "是否采用欺骗手段收集证据", "是否采用其他非法手段收集证据"] },
   fun investigating torture threat inducement deception otherIllegalMeans => ⟨investigating, (investigating.and ((((torture.or threat).or inducement).or deception).or otherIllegalMeans)), .negated, .negated⟩⟩

theorem article91Paragraph1_established :
    article91Paragraph1.expected .established .negated .negated .negated .negated .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article91Paragraph1.expected .established .undetermined .undetermined .undetermined .undetermined .established = ⟨.established, .established, .negated, .negated⟩ := by
  decide

theorem article91Paragraph1_gates :
    (article91Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article91Paragraph1.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article91Paragraph1_characterization (investigating : FactStatus) (torture : FactStatus) (threat : FactStatus) (inducement : FactStatus) (deception : FactStatus) (otherIllegalMeans : FactStatus) :
    (article91Paragraph1.expected investigating torture threat inducement deception otherIllegalMeans).first = investigating ∧
    (article91Paragraph1.expected investigating torture threat inducement deception otherIllegalMeans).second = (investigating.and ((((torture.or threat).or inducement).or deception).or otherIllegalMeans)) :=
  ⟨rfl, rfl⟩

@[legal_model] def article91Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 91, "2"⟩, "以非法手段收集的证据不得作为处罚的根据。"⟩
     methods := [.literal]
     conclusion := "以刑讯逼供、威胁、引诱、欺骗等非法手段收集的证据，不得作为处罚的根据。"
     scopeNote := "只核第91条第2款证据排除：五类非法手段逐项独立入参、任一确立即不得作为处罚根据，手段均未定时排除结论未定、均否定时本款排除未触发（不表示证据必然可作为处罚根据，仍须满足其他条文要求）；「等非法手段」完整范围待法学复核。"
     externalFacts := ["证据是否以刑讯逼供收集", "证据是否以威胁手段收集", "证据是否以引诱手段收集", "证据是否以欺骗手段收集", "证据是否以其他非法手段收集"] },
   fun byTorture byThreat byInducement byDeception byOtherIllegalMeans => ⟨((((byTorture.or byThreat).or byInducement).or byDeception).or byOtherIllegalMeans), .negated, .negated, .negated⟩⟩

theorem article91Paragraph2_established :
    article91Paragraph2.expected .established .undetermined .undetermined .undetermined .undetermined = ⟨.established, .negated, .negated, .negated⟩ := by
  decide

theorem article91Paragraph2_gates :
    (article91Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article91Paragraph2.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article91Paragraph2_characterization (byTorture : FactStatus) (byThreat : FactStatus) (byInducement : FactStatus) (byDeception : FactStatus) (byOtherIllegalMeans : FactStatus) :
    (article91Paragraph2.expected byTorture byThreat byInducement byDeception byOtherIllegalMeans).first = ((((byTorture.or byThreat).or byInducement).or byDeception).or byOtherIllegalMeans) :=
  rfl

@[legal_model] def article92Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 92, "1"⟩, "公安机关办理治安案件，有权向有关单位和个人收集、调取证据。有关单位和个人应当如实提供证据。"⟩
     methods := [.literal]
     conclusion := "公安机关办理治安案件，有权向有关单位和个人收集、调取证据；有关单位和个人应当如实提供证据。"
     scopeNote := "只核第92条第1款：收集调取权力与如实提供义务分列，有关单位与个人逐项独立入参；如实提供义务以公安机关依法收集、调取为前提入参，依法收集调取未定时该义务未定；权力确立不以依法收集调取入参为前提，两项门控不同。"
     externalFacts := ["公安机关是否在办理治安案件", "收集、调取对象是否为有关单位", "收集、调取对象是否为有关个人", "公安机关是否依法收集、调取证据"] },
   fun handlingCase targetUnit targetIndividual lawfulCollection => ⟨(handlingCase.and (targetUnit.or targetIndividual)), (lawfulCollection.and (targetUnit.or targetIndividual)), .negated, .negated⟩⟩

theorem article92Paragraph1_established :
    article92Paragraph1.expected .established .undetermined .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article92Paragraph1.expected .undetermined .established .undetermined .established = ⟨.undetermined, .established, .negated, .negated⟩ := by
  decide

theorem article92Paragraph1_gates :
    (article92Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article92Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article92Paragraph1_characterization (handlingCase : FactStatus) (targetUnit : FactStatus) (targetIndividual : FactStatus) (lawfulCollection : FactStatus) :
    (article92Paragraph1.expected handlingCase targetUnit targetIndividual lawfulCollection).first = (handlingCase.and (targetUnit.or targetIndividual)) ∧
    (article92Paragraph1.expected handlingCase targetUnit targetIndividual lawfulCollection).second = (lawfulCollection.and (targetUnit.or targetIndividual)) :=
  ⟨rfl, rfl⟩

@[legal_model] def article92Paragraph2 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 92, "2"⟩, "公安机关向有关单位和个人收集、调取证据时，应当告知其必须如实提供证据，以及伪造、隐匿、毁灭证据或者提供虚假证言应当承担的法律责任。"⟩
     methods := [.literal]
     conclusion := "公安机关向有关单位和个人收集、调取证据时，应当告知其必须如实提供证据，以及伪造、隐匿、毁灭证据或者提供虚假证言应当承担的法律责任。"
     scopeNote := "只核第92条第2款两项告知内容：向有关单位与向个人收集调取逐项独立入参、任一确立时两项告知义务同时确立，不以已经发生伪造、隐匿、毁灭证据或者提供虚假证言为前提；两项告知恒同状态，不能只告知其一。"
     externalFacts := ["公安机关是否向有关单位收集、调取证据", "公安机关是否向有关个人收集、调取证据"] },
   fun collectFromUnit collectFromIndividual => ⟨(collectFromUnit.or collectFromIndividual), (collectFromUnit.or collectFromIndividual), .negated, .negated⟩⟩

theorem article92Paragraph2_established :
    article92Paragraph2.expected .established .undetermined = ⟨.established, .established, .negated, .negated⟩ := by
  decide

theorem article92Paragraph2_gates :
    (article92Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article92Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article92Paragraph2_characterization (collectFromUnit : FactStatus) (collectFromIndividual : FactStatus) :
    (article92Paragraph2.expected collectFromUnit collectFromIndividual).first = (collectFromUnit.or collectFromIndividual) ∧
    (article92Paragraph2.expected collectFromUnit collectFromIndividual).second = (collectFromUnit.or collectFromIndividual) :=
  ⟨rfl, rfl⟩

@[legal_model] def article93 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 93, "1"⟩, "在办理刑事案件过程中以及其他执法办案机关在移送案件前依法收集的物证、书证、视听资料、电子数据等证据材料，可以作为治安案件的证据使用。"⟩
     methods := [.literal]
     conclusion := "在办理刑事案件过程中以及其他执法办案机关在移送案件前依法收集的物证、书证、视听资料、电子数据等证据材料，可以作为治安案件的证据使用。"
     scopeNote := "只核第93条证据材料可用性：刑事案件过程中收集与其他执法办案机关移送案件前收集逐项独立入参、依法收集为共同门控，物证、书证、视听资料、电子数据与等证据材料逐项独立入参；任一来源确立而依法收集未定时可用性未定；「依法」是否同时限定两类来源与「等证据材料」范围待法学复核；可以作为证据使用不表示必然采信。"
     externalFacts := ["证据材料是否在办理刑事案件过程中收集", "证据材料是否由其他执法办案机关在移送案件前收集", "证据材料是否依法收集", "证据材料是否为物证", "证据材料是否为书证", "证据材料是否为视听资料", "证据材料是否为电子数据", "证据材料是否为其他等证据材料"] },
   fun criminalProcess otherAgencyBeforeTransfer lawfullyCollected physicalEvidence documentaryEvidence audioVisualMaterial electronicData otherMaterial => ⟨(((criminalProcess.or otherAgencyBeforeTransfer).and lawfullyCollected).and ((((physicalEvidence.or documentaryEvidence).or audioVisualMaterial).or electronicData).or otherMaterial)), .negated, .negated, .negated⟩⟩

theorem article93_established :
    article93.expected .established .undetermined .established .negated .negated .negated .negated .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article93.expected .undetermined .established .undetermined .established .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article93_gates :
    (article93.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article93.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article93_characterization (criminalProcess : FactStatus) (otherAgencyBeforeTransfer : FactStatus) (lawfullyCollected : FactStatus) (physicalEvidence : FactStatus) (documentaryEvidence : FactStatus) (audioVisualMaterial : FactStatus) (electronicData : FactStatus) (otherMaterial : FactStatus) :
    (article93.expected criminalProcess otherAgencyBeforeTransfer lawfullyCollected physicalEvidence documentaryEvidence audioVisualMaterial electronicData otherMaterial).first = (((criminalProcess.or otherAgencyBeforeTransfer).and lawfullyCollected).and ((((physicalEvidence.or documentaryEvidence).or audioVisualMaterial).or electronicData).or otherMaterial)) :=
  rfl

@[legal_model] def article94 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 94, "1"⟩, "公安机关及其人民警察在办理治安案件时，对涉及的国家秘密、商业秘密、个人隐私或者个人信息，应当予以保密。"⟩
     methods := [.literal]
     conclusion := "公安机关及其人民警察在办理治安案件时，对涉及的国家秘密、商业秘密、个人隐私或者个人信息，应当予以保密。"
     scopeNote := "只核第94条保密义务：办理治安案件为门控，国家秘密、商业秘密、个人隐私与个人信息逐项独立入参、任一确立即触发保密义务，四类均未定时保密义务未定；未在办理治安案件时否定只表示本条未触发。"
     externalFacts := ["公安机关及其人民警察是否在办理治安案件", "是否涉及国家秘密", "是否涉及商业秘密", "是否涉及个人隐私", "是否涉及个人信息"] },
   fun handlingCase stateSecret commercialSecret personalPrivacy personalInfo => ⟨(handlingCase.and (((stateSecret.or commercialSecret).or personalPrivacy).or personalInfo)), .negated, .negated, .negated⟩⟩

theorem article94_established :
    article94.expected .established .undetermined .undetermined .undetermined .established = ⟨.established, .negated, .negated, .negated⟩ := by
  decide

theorem article94_gates :
    (article94.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article94.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article94_characterization (handlingCase : FactStatus) (stateSecret : FactStatus) (commercialSecret : FactStatus) (personalPrivacy : FactStatus) (personalInfo : FactStatus) :
    (article94.expected handlingCase stateSecret commercialSecret personalPrivacy personalInfo).first = (handlingCase.and (((stateSecret.or commercialSecret).or personalPrivacy).or personalInfo)) :=
  rfl

@[legal_model] def article95Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 95, "1"⟩, "人民警察在办理治安案件过程中，遇有下列情形之一的，应当回避；违反治安管理行为人、被侵害人或者其法定代理人也有权要求他们回避："⟩
     methods := [.literal]
     conclusion := "人民警察在办理治安案件过程中，是本案当事人或者当事人的近亲属，或者本人或者其近亲属与本案有利害关系，或者与本案当事人有其他关系、可能影响案件公正处理的，应当回避；违反治安管理行为人、被侵害人或者其法定代理人也有权要求他们回避。"
     scopeNote := "只核第95条第1款：引文止于镜像规范层所载冒号，三项回避情形据镜像条件字段逐项独立入参（当事人、近亲属、本人利害关系、近亲属利害关系、其他关系可能影响公正处理分别入参），任一确立即应当回避；要求回避权利以回避情形确立为前提，违反治安管理行为人、被侵害人与法定代理人逐项独立入参；情形确立而要求人类别未定时应当回避恒确立、要求回避权利未定。"
     externalFacts := ["人民警察是否为本案当事人", "人民警察是否为当事人的近亲属", "人民警察本人是否与本案有利害关系", "人民警察的近亲属是否与本案有利害关系", "人民警察是否与本案当事人有其他关系、可能影响案件公正处理", "要求回避者是否为违反治安管理行为人", "要求回避者是否为被侵害人", "要求回避者是否为违反治安管理行为人或者被侵害人的法定代理人"] },
   fun party closeRelativeOfParty selfInterest closeRelativeInterest otherRelationAffectingFairness requesterViolator requesterVictim requesterLegalAgent => ⟨((((party.or closeRelativeOfParty).or selfInterest).or closeRelativeInterest).or otherRelationAffectingFairness), (((((party.or closeRelativeOfParty).or selfInterest).or closeRelativeInterest).or otherRelationAffectingFairness).and ((requesterViolator.or requesterVictim).or requesterLegalAgent)), .negated, .negated⟩⟩

theorem article95Paragraph1_established :
    article95Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .established .undetermined .undetermined .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article95Paragraph1.expected .established .undetermined .undetermined .undetermined .undetermined .negated .negated .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article95Paragraph1.expected .negated .negated .negated .established .negated .negated .established .negated = ⟨.established, .established, .negated, .negated⟩ ∧
    article95Paragraph1.expected .negated .negated .negated .established .negated .negated .negated .negated = ⟨.established, .negated, .negated, .negated⟩ := by
  decide

theorem article95Paragraph1_gates :
    (article95Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article95Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article95Paragraph1_characterization (party : FactStatus) (closeRelativeOfParty : FactStatus) (selfInterest : FactStatus) (closeRelativeInterest : FactStatus) (otherRelationAffectingFairness : FactStatus) (requesterViolator : FactStatus) (requesterVictim : FactStatus) (requesterLegalAgent : FactStatus) :
    (article95Paragraph1.expected party closeRelativeOfParty selfInterest closeRelativeInterest otherRelationAffectingFairness requesterViolator requesterVictim requesterLegalAgent).first = ((((party.or closeRelativeOfParty).or selfInterest).or closeRelativeInterest).or otherRelationAffectingFairness) ∧
    (article95Paragraph1.expected party closeRelativeOfParty selfInterest closeRelativeInterest otherRelationAffectingFairness requesterViolator requesterVictim requesterLegalAgent).second = (((((party.or closeRelativeOfParty).or selfInterest).or closeRelativeInterest).or otherRelationAffectingFairness).and ((requesterViolator.or requesterVictim).or requesterLegalAgent)) :=
  ⟨rfl, rfl⟩

@[legal_model] def article95Paragraph2 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 95, "2"⟩, "人民警察的回避，由其所属的公安机关决定；公安机关负责人的回避，由上一级公安机关决定。"⟩
     methods := [.literal]
     conclusion := "人民警察的回避由其所属的公安机关决定；公安机关负责人的回避由上一级公安机关决定。"
     scopeNote := "只核第95条第2款回避决定机关：人民警察回避与公安机关负责人回避逐项独立入参、分别对应所属公安机关与上一级公安机关决定，两项不互相门控；同一人兼具负责人身份时两决定机关如何衔接待法学复核。"
     externalFacts := ["是否需要决定人民警察的回避", "是否需要决定公安机关负责人的回避"] },
   fun officerRecusal chiefRecusal => ⟨officerRecusal, chiefRecusal, .negated, .negated⟩⟩

theorem article95Paragraph2_established :
    article95Paragraph2.expected .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article95Paragraph2.expected .undetermined .established = ⟨.undetermined, .established, .negated, .negated⟩ := by
  decide

theorem article95Paragraph2_gates :
    (article95Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article95Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article95Paragraph2_characterization (officerRecusal : FactStatus) (chiefRecusal : FactStatus) :
    (article95Paragraph2.expected officerRecusal chiefRecusal).first = officerRecusal ∧
    (article95Paragraph2.expected officerRecusal chiefRecusal).second = chiefRecusal :=
  ⟨rfl, rfl⟩

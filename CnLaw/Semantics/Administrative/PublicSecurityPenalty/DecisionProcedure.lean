import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第111至116条 · 处罚决定程序证据、告知申辩、分流处理、法制审核、决定书与送达

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条、第36至46条、第47至60条、第61至74条、
第75至89条、第90至95条与第102至107条、既有登记
第27条、传唤询问专题（第96至101、108至110条）与
条号转致专题不触碰；本专题接续其未覆盖的第111至
116条处罚决定程序。

本专题只核第四章处罚程序第111至116条：第111条
本人陈述与其他证据；第112条决定前告知、陈述申辩
与复核采纳、未成年人告知、不得因陈述申辩加重；
第113条调查结束后的分流处理与集体讨论决定；
第114条法制审核与审核人员资格；第115条决定书
制作、载明内容与加盖印章；第116条宣告交付、送达
与拘留通知家属、送达被侵害人。

第111、112、113、114、116条部分引文分属镜像
规范层多项规范、逐句子串拼合；第114条第1款列举
情形与第115条第1款载明内容的逐项列举未见于镜像
规范层引文，以外部事实入参或者不逐项建模，均在
范围说明中写明、不编造镜像外文字。并列主体、情形
与处置逐项独立入参；合取与析取为强克莱尼语义，
任一析取分支确立时析取即确立，未定只在可能影响
结果时传播、不塌陷为否定、也不污染无关结论。
结论字段依次为第一至第四项处置触发状态，未设该
处置者记为否定；否定只表示本条该项处置未触发，
不表示其他条文无相应义务或者权利，见各模型范围
说明。二日为条文直写期限，不以小时近似。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.DecisionProcedure
open CnLaw CnLaw.Organization

/-- 程序处置结论：第一至第四项处置触发状态；未设该处置者记为否定。 -/
@[legal_model] structure ProcedureOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article111 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 111, "1"⟩, "对没有本人陈述，但其他证据能够证明案件事实的，可以作出治安管理处罚决定。但是，只有本人陈述，没有其他证据证明的，不能作出治安管理处罚决定。"⟩
     methods := [.literal]
     conclusion := "对没有本人陈述，但其他证据能够证明案件事实的，可以作出治安管理处罚决定；但是，只有本人陈述，没有其他证据证明的，不能作出治安管理处罚决定。"
     scopeNote := "只核第111条两项处置：没有本人陈述与其他证据能够证明案件事实合取为可以作出决定之前提，只有本人陈述与没有其他证据证明合取为不能作出决定之禁止，禁止确立时许可项否定、禁止未定而许可前提确立时许可项未定，不让矛盾输入同时推出许可与禁止。引文两句分属镜像规范层两项规范、逐句子串拼合。其他证据证明力的认定待法学复核。"
     externalFacts := ["是否没有本人陈述", "其他证据是否能够证明案件事实", "是否只有本人陈述", "是否没有其他证据证明"] },
   fun noOwnStatement otherEvidenceProves onlyOwnStatement noOtherEvidence => ⟨((noOwnStatement.and otherEvidenceProves).and (onlyOwnStatement.and noOtherEvidence).not), (onlyOwnStatement.and noOtherEvidence), .negated, .negated⟩⟩

theorem article111_established :
    article111.expected .established .established .negated .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article111.expected .established .established .established .established = ⟨.negated, .established, .negated, .negated⟩ ∧
    article111.expected .established .undetermined .negated .negated = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article111_gates :
    (article111.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article111.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article111_characterization (noOwnStatement : FactStatus) (otherEvidenceProves : FactStatus) (onlyOwnStatement : FactStatus) (noOtherEvidence : FactStatus) :
    (article111.expected noOwnStatement otherEvidenceProves onlyOwnStatement noOtherEvidence).first = ((noOwnStatement.and otherEvidenceProves).and (onlyOwnStatement.and noOtherEvidence).not) ∧
    (article111.expected noOwnStatement otherEvidenceProves onlyOwnStatement noOtherEvidence).second = (onlyOwnStatement.and noOtherEvidence) :=
  ⟨rfl, rfl⟩

@[legal_model] def article112Paragraph1 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 112, "1"⟩, "公安机关作出治安管理处罚决定前，应当告知违反治安管理行为人拟作出治安管理处罚的内容及事实、理由、依据，并告知违反治安管理行为人依法享有的权利。"⟩
     methods := [.literal]
     conclusion := "公安机关作出治安管理处罚决定前，应当告知违反治安管理行为人拟作出治安管理处罚的内容及事实、理由、依据，并告知违反治安管理行为人依法享有的权利。"
     scopeNote := "只核第112条第1款两项告知义务：告知拟作出处罚的内容及事实、理由、依据与告知依法享有的权利，均以作出治安管理处罚决定前为共同门控、恒同状态；内容、事实、理由、依据为告知事项的并列组成，不要求分别触发。"
     externalFacts := ["是否处于公安机关作出治安管理处罚决定前"] },
   fun beforeDecision => ⟨beforeDecision, beforeDecision, .negated, .negated⟩⟩

theorem article112Paragraph1_established :
    article112Paragraph1.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article112Paragraph1.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ := by
  decide

theorem article112Paragraph1_gates :
    (article112Paragraph1.expected .undetermined).first = .undetermined ∧
    (article112Paragraph1.expected .negated).first = .negated := by
  decide

theorem article112Paragraph1_characterization (beforeDecision : FactStatus) :
    (article112Paragraph1.expected beforeDecision).first = beforeDecision ∧
    (article112Paragraph1.expected beforeDecision).second = beforeDecision :=
  ⟨rfl, rfl⟩

@[legal_model] def article112Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 112, "2"⟩, "违反治安管理行为人有权陈述和申辩。公安机关必须充分听取违反治安管理行为人的意见，对违反治安管理行为人提出的事实、理由和证据，应当进行复核；违反治安管理行为人提出的事实、理由或者证据成立的，公安机关应当采纳。"⟩
     methods := [.literal]
     conclusion := "违反治安管理行为人有权陈述和申辩；公安机关必须充分听取违反治安管理行为人的意见，对违反治安管理行为人提出的事实、理由和证据，应当进行复核；违反治安管理行为人提出的事实、理由或者证据成立的，公安机关应当采纳。"
     scopeNote := "只核第112条第2款四项处置：陈述和申辩权利与充分听取意见义务以主体为违反治安管理行为人为门控；复核义务以行为人提出事实、理由和证据为门控，采纳义务另以所提出的事实、理由或者证据成立为条件，成立未定时采纳项未定。引文两句分属镜像规范层两项规范、逐句子串拼合。"
     externalFacts := ["主体是否为违反治安管理行为人", "违反治安管理行为人是否提出事实、理由和证据", "所提出的事实、理由或者证据是否成立"] },
   fun isViolator submittedMaterial submittedEstablished => ⟨isViolator, isViolator, submittedMaterial, (submittedMaterial.and submittedEstablished)⟩⟩

theorem article112Paragraph2_established :
    article112Paragraph2.expected .established .established .undetermined = ⟨.established, .established, .established, .undetermined⟩ ∧
    article112Paragraph2.expected .established .negated .negated = ⟨.established, .established, .negated, .negated⟩ ∧
    article112Paragraph2.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article112Paragraph2.expected .established .established .negated = ⟨.established, .established, .established, .negated⟩ := by
  decide

theorem article112Paragraph2_gates :
    (article112Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article112Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article112Paragraph2_characterization (isViolator : FactStatus) (submittedMaterial : FactStatus) (submittedEstablished : FactStatus) :
    (article112Paragraph2.expected isViolator submittedMaterial submittedEstablished).first = isViolator ∧
    (article112Paragraph2.expected isViolator submittedMaterial submittedEstablished).second = isViolator ∧
    (article112Paragraph2.expected isViolator submittedMaterial submittedEstablished).third = submittedMaterial ∧
    (article112Paragraph2.expected isViolator submittedMaterial submittedEstablished).fourth = (submittedMaterial.and submittedEstablished) :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article112Paragraph3 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 112, "3"⟩, "违反治安管理行为人不满十八周岁的，还应当依照前两款的规定告知未成年人的父母或者其他监护人，充分听取其意见。"⟩
     methods := [.literal]
     conclusion := "违反治安管理行为人不满十八周岁的，还应当依照前两款的规定告知未成年人的父母或者其他监护人，充分听取其意见。"
     scopeNote := "只核第112条第3款两项处置：依照前两款告知未成年人的父母或者其他监护人与充分听取其意见，均以违反治安管理行为人不满十八周岁为共同门控；父母与其他监护人为并列告知对象、不要求两者同时告知；不满十八周岁的年龄认定为外部事实。"
     externalFacts := ["违反治安管理行为人是否未满十八周岁"] },
   fun underEighteen => ⟨underEighteen, underEighteen, .negated, .negated⟩⟩

theorem article112Paragraph3_established :
    article112Paragraph3.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article112Paragraph3.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ := by
  decide

theorem article112Paragraph3_gates :
    (article112Paragraph3.expected .undetermined).first = .undetermined ∧
    (article112Paragraph3.expected .negated).first = .negated := by
  decide

theorem article112Paragraph3_characterization (underEighteen : FactStatus) :
    (article112Paragraph3.expected underEighteen).first = underEighteen ∧
    (article112Paragraph3.expected underEighteen).second = underEighteen :=
  ⟨rfl, rfl⟩

@[legal_model] def article112Paragraph4 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 112, "4"⟩, "公安机关不得因违反治安管理行为人的陈述、申辩而加重其处罚。"⟩
     methods := [.literal]
     conclusion := "公安机关不得因违反治安管理行为人的陈述、申辩而加重其处罚。"
     scopeNote := "只核第112条第4款禁止：陈述与申辩逐项独立入参、任一确立即不得因之加重处罚；两者均未定时禁止项未定，不塌陷为否定。"
     externalFacts := ["违反治安管理行为人是否作出陈述", "违反治安管理行为人是否作出申辩"] },
   fun madeStatement madeDefense => ⟨(madeStatement.or madeDefense), .negated, .negated, .negated⟩⟩

theorem article112Paragraph4_established :
    article112Paragraph4.expected .undetermined .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article112Paragraph4.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article112Paragraph4_gates :
    (article112Paragraph4.expected .undetermined .undetermined).first = .undetermined ∧
    (article112Paragraph4.expected .negated .negated).first = .negated := by
  decide

theorem article112Paragraph4_characterization (madeStatement : FactStatus) (madeDefense : FactStatus) :
    (article112Paragraph4.expected madeStatement madeDefense).first = (madeStatement.or madeDefense) :=
  rfl

@[legal_model] def article113Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 113, "1"⟩, "治安案件调查结束后，公安机关应当根据不同情况，分别作出以下处理：（一）确有依法应当给予治安管理处罚的违法行为的，根据情节轻重及具体情况，作出处罚决定；（二）依法不予处罚的，或者违法事实不能成立的，作出不予处罚决定；（三）违法行为已涉嫌犯罪的，移送有关主管机关依法追究刑事责任；（四）发现违反治安管理行为人有其他违法行为的，在对违反治安管理行为作出处罚决定的同时，通知或者移送有关主管机关处理。"⟩
     methods := [.literal]
     conclusion := "治安案件调查结束后，公安机关应当根据不同情况分别作出处理：确有依法应当给予治安管理处罚的违法行为的，根据情节轻重及具体情况作出处罚决定；依法不予处罚的，或者违法事实不能成立的，作出不予处罚决定；违法行为已涉嫌犯罪的，移送有关主管机关依法追究刑事责任；发现违反治安管理行为人有其他违法行为的，在对违反治安管理行为作出处罚决定的同时，通知或者移送有关主管机关处理。"
     scopeNote := "只核第113条第1款四项分流处置，均以治安案件调查结束为共同门控：处罚决定以确有依法应当给予治安管理处罚的违法行为为条件，不予处罚决定以依法不予处罚与违法事实不能成立逐项独立入参、任一确立即触发，移送追究刑事责任以违法行为已涉嫌犯罪为条件，通知或者移送有关主管机关处理另以发现其他违法行为并同时作出处罚决定为条件。引文五句分属镜像规范层五项规范、逐句子串拼合。各分流情形之间的优先关系待法学复核。"
     externalFacts := ["治安案件调查是否已经结束", "是否确有依法应当给予治安管理处罚的违法行为", "是否依法不予处罚", "违法事实是否不能成立", "违法行为是否已涉嫌犯罪", "是否发现违反治安管理行为人有其他违法行为"] },
   fun investigationEnded punishableViolation legallyNoPunishment factsNotEstablished suspectedCrime otherViolationFound => ⟨(investigationEnded.and punishableViolation), (investigationEnded.and (legallyNoPunishment.or factsNotEstablished)), (investigationEnded.and suspectedCrime), (investigationEnded.and (punishableViolation.and otherViolationFound))⟩⟩

theorem article113Paragraph1_established :
    article113Paragraph1.expected .established .established .negated .undetermined .negated .established = ⟨.established, .undetermined, .negated, .established⟩ ∧
    article113Paragraph1.expected .established .negated .undetermined .established .established .negated = ⟨.negated, .established, .established, .negated⟩ := by
  decide

theorem article113Paragraph1_gates :
    (article113Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article113Paragraph1.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article113Paragraph1_characterization (investigationEnded : FactStatus) (punishableViolation : FactStatus) (legallyNoPunishment : FactStatus) (factsNotEstablished : FactStatus) (suspectedCrime : FactStatus) (otherViolationFound : FactStatus) :
    (article113Paragraph1.expected investigationEnded punishableViolation legallyNoPunishment factsNotEstablished suspectedCrime otherViolationFound).first = (investigationEnded.and punishableViolation) ∧
    (article113Paragraph1.expected investigationEnded punishableViolation legallyNoPunishment factsNotEstablished suspectedCrime otherViolationFound).second = (investigationEnded.and (legallyNoPunishment.or factsNotEstablished)) ∧
    (article113Paragraph1.expected investigationEnded punishableViolation legallyNoPunishment factsNotEstablished suspectedCrime otherViolationFound).third = (investigationEnded.and suspectedCrime) ∧
    (article113Paragraph1.expected investigationEnded punishableViolation legallyNoPunishment factsNotEstablished suspectedCrime otherViolationFound).fourth = (investigationEnded.and (punishableViolation.and otherViolationFound)) :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article113Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 113, "2"⟩, "对情节复杂或者重大违法行为给予治安管理处罚，公安机关负责人应当集体讨论决定。"⟩
     methods := [.literal]
     conclusion := "对情节复杂或者重大违法行为给予治安管理处罚，公安机关负责人应当集体讨论决定。"
     scopeNote := "只核第113条第2款集体讨论决定：情节复杂与重大违法行为逐项独立入参、任一确立且给予治安管理处罚时，公安机关负责人应当集体讨论决定；情节复杂与重大的认定待法学复核。"
     externalFacts := ["是否情节复杂", "是否为重大违法行为", "是否给予治安管理处罚"] },
   fun complexCircumstances majorViolation givingPunishment => ⟨((complexCircumstances.or majorViolation).and givingPunishment), .negated, .negated, .negated⟩⟩

theorem article113Paragraph2_established :
    article113Paragraph2.expected .undetermined .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article113Paragraph2.expected .undetermined .undetermined .established = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article113Paragraph2_gates :
    (article113Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article113Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article113Paragraph2_characterization (complexCircumstances : FactStatus) (majorViolation : FactStatus) (givingPunishment : FactStatus) :
    (article113Paragraph2.expected complexCircumstances majorViolation givingPunishment).first = ((complexCircumstances.or majorViolation).and givingPunishment) :=
  rfl

@[legal_model] def article114Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 114, "1"⟩, "有下列情形之一的，在公安机关作出治安管理处罚决定之前，应当由从事治安管理处罚决定法制审核的人员进行法制审核；未经法制审核或者审核未通过的，不得作出决定："⟩
     methods := [.literal]
     conclusion := "有下列情形之一的，在公安机关作出治安管理处罚决定之前，应当由从事治安管理处罚决定法制审核的人员进行法制审核；未经法制审核或者审核未通过的，不得作出决定。"
     scopeNote := "只核第114条第1款两项处置：法制审核以有法定列举情形之一并处于作出决定之前为条件，不得作出决定之禁止以有法定列举情形之一且未经法制审核或者审核未通过为条件，未经审核与审核未通过逐项独立入参。引文两句分属镜像规范层两项规范、逐句子串拼合；列举情形的逐项内容未见于镜像规范层引文，以外部事实入参、不编造镜像外文字，待法学复核。"
     externalFacts := ["是否有第114条第1款列举情形之一", "是否处于公安机关作出治安管理处罚决定之前", "是否未经法制审核", "法制审核是否未通过"] },
   fun listedCircumstance beforeDecision notReviewed reviewNotPassed => ⟨(listedCircumstance.and beforeDecision), (listedCircumstance.and (notReviewed.or reviewNotPassed)), .negated, .negated⟩⟩

theorem article114Paragraph1_established :
    article114Paragraph1.expected .established .established .undetermined .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article114Paragraph1.expected .established .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article114Paragraph1.expected .negated .established .established .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article114Paragraph1_gates :
    (article114Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article114Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article114Paragraph1_characterization (listedCircumstance : FactStatus) (beforeDecision : FactStatus) (notReviewed : FactStatus) (reviewNotPassed : FactStatus) :
    (article114Paragraph1.expected listedCircumstance beforeDecision notReviewed reviewNotPassed).first = (listedCircumstance.and beforeDecision) ∧
    (article114Paragraph1.expected listedCircumstance beforeDecision notReviewed reviewNotPassed).second = (listedCircumstance.and (notReviewed.or reviewNotPassed)) :=
  ⟨rfl, rfl⟩

@[legal_model] def article114Paragraph2 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 114, "2"⟩, "公安机关中初次从事治安管理处罚决定法制审核的人员，应当通过国家统一法律职业资格考试取得法律职业资格。"⟩
     methods := [.literal]
     conclusion := "公安机关中初次从事治安管理处罚决定法制审核的人员，应当通过国家统一法律职业资格考试取得法律职业资格。"
     scopeNote := "只核第114条第2款资格要求：初次从事治安管理处罚决定法制审核的人员应当通过国家统一法律职业资格考试取得法律职业资格，以初次从事该项法制审核为门控；非初次从事者否定只表示本款未触发，不表示无其他资格要求。"
     externalFacts := ["是否为公安机关中初次从事治安管理处罚决定法制审核的人员"] },
   fun firstTimeReviewer => ⟨firstTimeReviewer, .negated, .negated, .negated⟩⟩

theorem article114Paragraph2_established :
    article114Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article114Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article114Paragraph2_gates :
    (article114Paragraph2.expected .undetermined).first = .undetermined ∧
    (article114Paragraph2.expected .negated).first = .negated := by
  decide

theorem article114Paragraph2_characterization (firstTimeReviewer : FactStatus) :
    (article114Paragraph2.expected firstTimeReviewer).first = firstTimeReviewer :=
  rfl

@[legal_model] def article115Paragraph1 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 115, "1"⟩, "公安机关作出治安管理处罚决定的，应当制作治安管理处罚决定书。决定书应当载明下列内容："⟩
     methods := [.literal]
     conclusion := "公安机关作出治安管理处罚决定的，应当制作治安管理处罚决定书，决定书应当载明下列内容。"
     scopeNote := "只核第115条第1款两项处置：制作治安管理处罚决定书与决定书载明下列内容均以作出治安管理处罚决定为共同门控；载明内容的逐项列举未见于镜像规范层引文，不逐项建模、不编造镜像外文字，待法学复核。"
     externalFacts := ["公安机关是否作出治安管理处罚决定"] },
   fun decisionMade => ⟨decisionMade, decisionMade, .negated, .negated⟩⟩

theorem article115Paragraph1_established :
    article115Paragraph1.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article115Paragraph1.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ := by
  decide

theorem article115Paragraph1_gates :
    (article115Paragraph1.expected .undetermined).first = .undetermined ∧
    (article115Paragraph1.expected .negated).first = .negated := by
  decide

theorem article115Paragraph1_characterization (decisionMade : FactStatus) :
    (article115Paragraph1.expected decisionMade).first = decisionMade ∧
    (article115Paragraph1.expected decisionMade).second = decisionMade :=
  ⟨rfl, rfl⟩

@[legal_model] def article115Paragraph2 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 115, "2"⟩, "决定书应当由作出处罚决定的公安机关加盖印章。"⟩
     methods := [.literal]
     conclusion := "决定书应当由作出处罚决定的公安机关加盖印章。"
     scopeNote := "只核第115条第2款加盖印章义务：以决定书已由作出处罚决定的公安机关作出为门控，印章由作出处罚决定的公安机关加盖、不以其他机关印章替代的认定为外部事实。"
     externalFacts := ["决定书是否由作出处罚决定的公安机关作出"] },
   fun decisionByOrgan => ⟨decisionByOrgan, .negated, .negated, .negated⟩⟩

theorem article115Paragraph2_established :
    article115Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article115Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article115Paragraph2_gates :
    (article115Paragraph2.expected .undetermined).first = .undetermined ∧
    (article115Paragraph2.expected .negated).first = .negated := by
  decide

theorem article115Paragraph2_characterization (decisionByOrgan : FactStatus) :
    (article115Paragraph2.expected decisionByOrgan).first = decisionByOrgan :=
  rfl

@[legal_model] def article116Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 116, "1"⟩, "公安机关应当向被处罚人宣告治安管理处罚决定书，并当场交付被处罚人；无法当场向被处罚人宣告的，应当在二日以内送达被处罚人。决定给予行政拘留处罚的，应当及时通知被处罚人的家属。"⟩
     methods := [.literal]
     conclusion := "公安机关应当向被处罚人宣告治安管理处罚决定书，并当场交付被处罚人；无法当场向被处罚人宣告的，应当在二日以内送达被处罚人；决定给予行政拘留处罚的，应当及时通知被处罚人的家属。"
     scopeNote := "只核第116条第1款三项处置：宣告并当场交付以决定书已作出且并非无法当场宣告为条件，无法当场宣告未定时该项未定；二日以内送达以决定书已作出且无法当场宣告为条件，二日为条文直写期限、不另设计算；及时通知家属以决定给予行政拘留处罚为独立门控，不被宣告方式污染。引文两句分属镜像规范层两项规范、逐句子串拼合。及时的时限认定待法学复核。"
     externalFacts := ["治安管理处罚决定书是否已作出", "是否无法当场向被处罚人宣告", "是否决定给予行政拘留处罚"] },
   fun decisionDocumentMade cannotAnnounceOnSpot detentionDecided => ⟨(decisionDocumentMade.and cannotAnnounceOnSpot.not), (decisionDocumentMade.and cannotAnnounceOnSpot), detentionDecided, .negated⟩⟩

theorem article116Paragraph1_established :
    article116Paragraph1.expected .established .undetermined .established = ⟨.undetermined, .undetermined, .established, .negated⟩ ∧
    article116Paragraph1.expected .established .established .negated = ⟨.negated, .established, .negated, .negated⟩ ∧
    article116Paragraph1.expected .established .negated .negated = ⟨.established, .negated, .negated, .negated⟩ := by
  decide

theorem article116Paragraph1_gates :
    (article116Paragraph1.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article116Paragraph1.expected .negated .negated .negated).first = .negated := by
  decide

theorem article116Paragraph1_characterization (decisionDocumentMade : FactStatus) (cannotAnnounceOnSpot : FactStatus) (detentionDecided : FactStatus) :
    (article116Paragraph1.expected decisionDocumentMade cannotAnnounceOnSpot detentionDecided).first = (decisionDocumentMade.and cannotAnnounceOnSpot.not) ∧
    (article116Paragraph1.expected decisionDocumentMade cannotAnnounceOnSpot detentionDecided).second = (decisionDocumentMade.and cannotAnnounceOnSpot) ∧
    (article116Paragraph1.expected decisionDocumentMade cannotAnnounceOnSpot detentionDecided).third = detentionDecided :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article116Paragraph2 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 116, "2"⟩, "有被侵害人的，公安机关应当将决定书送达被侵害人。"⟩
     methods := [.literal]
     conclusion := "有被侵害人的，公安机关应当将决定书送达被侵害人。"
     scopeNote := "只核第116条第2款送达义务：将决定书送达被侵害人以有被侵害人且决定书已作出为合取条件；无被侵害人时否定只表示本款未触发。"
     externalFacts := ["是否有被侵害人", "决定书是否已作出"] },
   fun hasVictim decisionDocumentMade => ⟨(hasVictim.and decisionDocumentMade), .negated, .negated, .negated⟩⟩

theorem article116Paragraph2_established :
    article116Paragraph2.expected .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article116Paragraph2.expected .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article116Paragraph2_gates :
    (article116Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article116Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article116Paragraph2_characterization (hasVictim : FactStatus) (decisionDocumentMade : FactStatus) :
    (article116Paragraph2.expected hasVictim decisionDocumentMade).first = (hasVictim.and decisionDocumentMade) :=
  rfl

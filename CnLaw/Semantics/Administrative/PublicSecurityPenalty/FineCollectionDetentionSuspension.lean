import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第123至130条 · 罚款缴纳收缴、拘留暂缓执行、担保人与保证金

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条、第36至46条、第47至60条、第61至74条、
第75至89条、第90至95条、第102至107条、第111至
116条与第117至122条、既有登记第27条、传唤询问
专题（第96至101、108至110条）与条号转致专题不
触碰；本专题接续其未覆盖的第123至130条。

本专题只核第四章处罚程序第123至130条：第123条
罚款缴纳与当场收缴；第124条当场收缴罚款交至
公安机关与缴付银行；第125条专用票据与拒绝缴纳；
第126条暂缓执行行政拘留申请、暂缓执行与出所；
第127条担保人条件；第128条担保义务与担保人
罚款；第129条保证金没收与拘留决定仍应执行；
第130条保证金退还。

第123条引文止于冒号、第127条引文止于冒号，列举
未见于镜像规范层原文，相关情形与条件据镜像规范
层条件、定义字段逐项入参并在范围说明中披露，不
补造引文；第123、124、125、126条部分引文分属镜像
规范层多项规范、逐句子串拼合，均在范围说明中
写明。并列主体、情形与处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即
确立，未定只在可能影响结果时传播、不塌陷为否定、
也不污染无关结论。结论字段依次为第一至第四项
处置触发状态，未设该处置者记为否定；否定只表示
本条该项处置未触发，不表示其他条文无相应义务
或者权利，见各模型范围说明。金额以整数分计，
二百元为20000分、每日行政拘留二百元为每日
20000分、三千元为300000分，含本数边界逐项断言；
十五日、二日为条文直写期限，不另行近似。行政
拘留日数为零属非法输入，保证金项记为未定而不
落否定分支；担保人已确立时保证金输入不影响
暂缓执行结论。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.FineCollectionDetentionSuspension
open CnLaw CnLaw.Organization

/-- 执行处置结论：第一至第四项处置触发状态；未设该处置者记为否定。 -/
@[legal_model] structure ExecutionOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article123 :
    LegalModel (FactStatus → Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 123, "1"⟩, "受到罚款处罚的人应当自收到处罚决定书之日起十五日以内，到指定的银行或者通过电子支付系统缴纳罚款。但是，有下列情形之一的，人民警察可以当场收缴罚款："⟩
     methods := [.literal]
     conclusion := "受到罚款处罚的人应当自收到处罚决定书之日起十五日以内，到指定的银行或者通过电子支付系统缴纳罚款。但是，有下列情形之一的，人民警察可以当场收缴罚款："
     scopeNote := "只核第123条两项处置：十五日以内到指定的银行或者通过电子支付系统缴纳罚款以受到罚款处罚的人收到处罚决定书为门控，十五日为条文直写期限、不另设计算；人民警察可以当场收缴罚款以三种情形之一为条件，三种情形逐项独立入参——被处二百元以下罚款且被处罚人对罚款无异议（罚款以整数分计、二百元即20000分、含本数），在边远、水上、交通不便地区、旅客列车上或者口岸缴纳罚款确有困难且经被处罚人提出，被处罚人在当地没有固定住所且不当场收缴事后难以执行。引文第二句止于冒号、列举未见于镜像规范层原文，三种情形据镜像规范层条件字段逐项入参并在此披露，不补造引文。任一情形确立时当场收缴许可确立，其余情形未定不污染。"
     externalFacts := ["受到罚款处罚的人是否收到处罚决定书", "被处罚款金额（整数分）", "被处罚人对罚款是否无异议", "是否在边远、水上、交通不便地区、旅客列车上或者口岸到指定银行或电子支付系统缴纳罚款确有困难", "是否经被处罚人提出当场收缴", "被处罚人是否在当地没有固定住所", "是否不当场收缴事后难以执行"] },
   fun receivedDecision fineCents noObjection paymentDifficulty proposedByPunished noFixedResidence hardToExecuteLater => ⟨receivedDecision, (((if fineCents ≤ 20000 then FactStatus.established else FactStatus.negated).and noObjection).or ((paymentDifficulty.and proposedByPunished).or (noFixedResidence.and hardToExecuteLater))), .negated, .negated⟩⟩

theorem article123_established :
    article123.expected .established 20000 .established .negated .negated .negated .negated = ⟨.established, .established, .negated, .negated⟩ ∧
    article123.expected .established 20001 .established .negated .negated .undetermined .established = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article123.expected .negated 999999 .negated .established .established .negated .negated = ⟨.negated, .established, .negated, .negated⟩ := by
  decide

theorem article123_gates :
    (article123.expected .undetermined 0 .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article123.expected .negated 0 .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article123_characterization (receivedDecision : FactStatus) (fineCents : Nat) (noObjection : FactStatus) (paymentDifficulty : FactStatus) (proposedByPunished : FactStatus) (noFixedResidence : FactStatus) (hardToExecuteLater : FactStatus) :
    (article123.expected receivedDecision fineCents noObjection paymentDifficulty proposedByPunished noFixedResidence hardToExecuteLater).first = receivedDecision ∧
    (article123.expected receivedDecision fineCents noObjection paymentDifficulty proposedByPunished noFixedResidence hardToExecuteLater).second = (((if fineCents ≤ 20000 then FactStatus.established else FactStatus.negated).and noObjection).or ((paymentDifficulty.and proposedByPunished).or (noFixedResidence.and hardToExecuteLater))) :=
  ⟨rfl, rfl⟩

@[legal_model] def article124 :
    LegalModel (FactStatus → FactStatus → FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 124, "1"⟩, "人民警察当场收缴的罚款，应当自收缴罚款之日起二日以内，交至所属的公安机关；在水上、旅客列车上当场收缴的罚款，应当自抵岸或者到站之日起二日以内，交至所属的公安机关；公安机关应当自收到罚款之日起二日以内将罚款缴付指定的银行。"⟩
     methods := [.literal]
     conclusion := "人民警察当场收缴的罚款，应当自收缴罚款之日起二日以内，交至所属的公安机关；在水上、旅客列车上当场收缴的罚款，应当自抵岸或者到站之日起二日以内，交至所属的公安机关；公安机关应当自收到罚款之日起二日以内将罚款缴付指定的银行。"
     scopeNote := "只核第124条三项处置：非水上、旅客列车上当场收缴的罚款自收缴罚款之日起二日以内交至所属的公安机关，水上、旅客列车上当场收缴的罚款自抵岸或者到站之日起二日以内交至所属的公安机关，两项以是否在水上、旅客列车上当场收缴区分、该事实未定时两项均未定；公安机关自收到罚款之日起二日以内将罚款缴付指定的银行以公安机关收到罚款为门控。二日为条文直写期限、不另设计算。引文分属镜像规范层两项规范、逐句子串拼合，第一项规范原文无句末标点、拼合处以分号连接并在此披露。"
     externalFacts := ["人民警察是否当场收缴罚款", "是否在水上、旅客列车上当场收缴罚款", "公安机关是否收到罚款"] },
   fun collectedOnSpot onWaterOrTrain organReceivedFine => ⟨(collectedOnSpot.and onWaterOrTrain.not), (collectedOnSpot.and onWaterOrTrain), organReceivedFine, .negated⟩⟩

theorem article124_established :
    article124.expected .established .negated .undetermined = ⟨.established, .negated, .undetermined, .negated⟩ ∧
    article124.expected .established .established .established = ⟨.negated, .established, .established, .negated⟩ ∧
    article124.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ := by
  decide

theorem article124_gates :
    (article124.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article124.expected .negated .negated .negated).first = .negated := by
  decide

theorem article124_characterization (collectedOnSpot : FactStatus) (onWaterOrTrain : FactStatus) (organReceivedFine : FactStatus) :
    (article124.expected collectedOnSpot onWaterOrTrain organReceivedFine).first = (collectedOnSpot.and onWaterOrTrain.not) ∧
    (article124.expected collectedOnSpot onWaterOrTrain organReceivedFine).second = (collectedOnSpot.and onWaterOrTrain) ∧
    (article124.expected collectedOnSpot onWaterOrTrain organReceivedFine).third = organReceivedFine :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article125 :
    LegalModel (FactStatus → FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 125, "1"⟩, "人民警察当场收缴罚款的，应当向被处罚人出具省级以上人民政府财政部门统一制发的专用票据；不出具统一制发的专用票据的，被处罚人有权拒绝缴纳罚款。"⟩
     methods := [.literal]
     conclusion := "人民警察当场收缴罚款的，应当向被处罚人出具省级以上人民政府财政部门统一制发的专用票据；不出具统一制发的专用票据的，被处罚人有权拒绝缴纳罚款。"
     scopeNote := "只核第125条两项处置：出具省级以上人民政府财政部门统一制发的专用票据以人民警察当场收缴罚款为门控；被处罚人有权拒绝缴纳罚款以当场收缴罚款且不出具统一制发的专用票据为合取条件，未当场收缴时该项否定只表示本条拒绝权未触发。引文分属镜像规范层两项规范、逐句子串拼合，第一项规范原文无句末标点、拼合处以分号连接并在此披露。"
     externalFacts := ["人民警察是否当场收缴罚款", "是否不出具统一制发的专用票据"] },
   fun collectedOnSpot receiptNotIssued => ⟨collectedOnSpot, (collectedOnSpot.and receiptNotIssued), .negated, .negated⟩⟩

theorem article125_established :
    article125.expected .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article125.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article125.expected .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article125_gates :
    (article125.expected .undetermined .undetermined).first = .undetermined ∧
    (article125.expected .negated .negated).first = .negated := by
  decide

theorem article125_characterization (collectedOnSpot : FactStatus) (receiptNotIssued : FactStatus) :
    (article125.expected collectedOnSpot receiptNotIssued).first = collectedOnSpot ∧
    (article125.expected collectedOnSpot receiptNotIssued).second = (collectedOnSpot.and receiptNotIssued) :=
  ⟨rfl, rfl⟩

@[legal_model] def article126Paragraph1Application :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 126, "1"⟩, "被处罚人不服行政拘留处罚决定，申请行政复议、提起行政诉讼的，遇有参加升学考试、子女出生或者近亲属病危、死亡等情形的，可以向公安机关提出暂缓执行行政拘留的申请。"⟩
     methods := [.literal]
     conclusion := "被处罚人不服行政拘留处罚决定，申请行政复议、提起行政诉讼的，遇有参加升学考试、子女出生或者近亲属病危、死亡等情形的，可以向公安机关提出暂缓执行行政拘留的申请。"
     scopeNote := "只核第126条第1款第一句提出暂缓执行行政拘留申请之许可：以被处罚人不服行政拘留处罚决定为前提，并合取申请行政复议或者提起行政诉讼之一（逐项独立入参），再合取参加升学考试、子女出生、近亲属病危、近亲属死亡或者等字所指其他情形之一（逐项独立入参）；任一合取组确立分支存在时该组未定不污染。等字所指其他情形的范围待法学复核。"
     externalFacts := ["被处罚人是否不服行政拘留处罚决定", "是否申请行政复议", "是否提起行政诉讼", "是否遇有参加升学考试情形", "是否遇有子女出生情形", "是否遇有近亲属病危情形", "是否遇有近亲属死亡情形", "是否遇有等字所指其他情形"] },
   fun dissatisfiedDetention reconsiderationApplied litigationFiled entranceExam childBirth relativeCritical relativeDeath otherCircumstance => ⟨(dissatisfiedDetention.and ((reconsiderationApplied.or litigationFiled).and ((((entranceExam.or childBirth).or relativeCritical).or relativeDeath).or otherCircumstance))), .negated, .negated, .negated⟩⟩

theorem article126Paragraph1Application_established :
    article126Paragraph1Application.expected .established .undetermined .established .negated .negated .undetermined .established .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article126Paragraph1Application.expected .established .established .negated .negated .negated .negated .negated .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article126Paragraph1Application.expected .established .negated .negated .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article126Paragraph1Application_gates :
    (article126Paragraph1Application.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article126Paragraph1Application.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article126Paragraph1Application_characterization (dissatisfiedDetention : FactStatus) (reconsiderationApplied : FactStatus) (litigationFiled : FactStatus) (entranceExam : FactStatus) (childBirth : FactStatus) (relativeCritical : FactStatus) (relativeDeath : FactStatus) (otherCircumstance : FactStatus) :
    (article126Paragraph1Application.expected dissatisfiedDetention reconsiderationApplied litigationFiled entranceExam childBirth relativeCritical relativeDeath otherCircumstance).first = (dissatisfiedDetention.and ((reconsiderationApplied.or litigationFiled).and ((((entranceExam.or childBirth).or relativeCritical).or relativeDeath).or otherCircumstance))) :=
  rfl

@[legal_model] def article126Paragraph1Suspension :
    LegalModel (FactStatus → FactStatus → Nat → Nat → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 126, "1"⟩, "公安机关认为暂缓执行行政拘留不致发生社会危险的，由被处罚人或者其近亲属提出符合本法第一百二十七条规定条件的担保人，或者按每日行政拘留二百元的标准交纳保证金，行政拘留的处罚决定暂缓执行。"⟩
     methods := [.literal]
     conclusion := "公安机关认为暂缓执行行政拘留不致发生社会危险的，由被处罚人或者其近亲属提出符合本法第一百二十七条规定条件的担保人，或者按每日行政拘留二百元的标准交纳保证金，行政拘留的处罚决定暂缓执行。"
     scopeNote := "只核第126条第1款第二句行政拘留处罚决定暂缓执行：以公安机关认为暂缓执行行政拘留不致发生社会危险为前提，并合取由被处罚人或者其近亲属提出符合本法第一百二十七条规定条件的担保人、或者按每日行政拘留二百元的标准交纳保证金之一；担保人资格为带第一百二十七条限定的外部事实。保证金以整数分计、每日二百元即20000分，按行政拘留日数乘以20000分核对已交纳金额是否达到该标准；日数为零属非法输入、保证金项记为未定而不落否定分支，担保人已确立时保证金输入不影响结果。保证金须恰按标准交纳还是达到标准即可待法学复核。"
     externalFacts := ["公安机关是否认为暂缓执行行政拘留不致发生社会危险", "是否由被处罚人或者其近亲属提出符合本法第一百二十七条规定条件的担保人", "行政拘留日数", "已交纳保证金金额（整数分）"] },
   fun noSocialDanger qualifiedGuarantorProposed detentionDays bondCents => ⟨(noSocialDanger.and (qualifiedGuarantorProposed.or (if detentionDays = 0 then FactStatus.undetermined else if detentionDays * 20000 ≤ bondCents then FactStatus.established else FactStatus.negated))), .negated, .negated, .negated⟩⟩

theorem article126Paragraph1Suspension_established :
    article126Paragraph1Suspension.expected .established .negated 3 60000 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article126Paragraph1Suspension.expected .established .negated 3 59999 = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article126Paragraph1Suspension.expected .established .established 0 0 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article126Paragraph1Suspension.expected .established .negated 0 0 = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article126Paragraph1Suspension.expected .undetermined .established 1 20000 = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article126Paragraph1Suspension_gates :
    (article126Paragraph1Suspension.expected .undetermined .undetermined 0 0).first = .undetermined ∧
    (article126Paragraph1Suspension.expected .negated .negated 0 0).first = .negated := by
  decide

theorem article126Paragraph1Suspension_characterization (noSocialDanger : FactStatus) (qualifiedGuarantorProposed : FactStatus) (detentionDays : Nat) (bondCents : Nat) :
    (article126Paragraph1Suspension.expected noSocialDanger qualifiedGuarantorProposed detentionDays bondCents).first = (noSocialDanger.and (qualifiedGuarantorProposed.or (if detentionDays = 0 then FactStatus.undetermined else if detentionDays * 20000 ≤ bondCents then FactStatus.established else FactStatus.negated))) :=
  rfl

@[legal_model] def article126Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 126, "2"⟩, "正在被执行行政拘留处罚的人遇有参加升学考试、子女出生或者近亲属病危、死亡等情形，被拘留人或者其近亲属申请出所的，由公安机关依照前款规定执行。被拘留人出所的时间不计入拘留期限。"⟩
     methods := [.literal]
     conclusion := "正在被执行行政拘留处罚的人遇有参加升学考试、子女出生或者近亲属病危、死亡等情形，被拘留人或者其近亲属申请出所的，由公安机关依照前款规定执行。被拘留人出所的时间不计入拘留期限。"
     scopeNote := "只核第126条第2款两项处置：由公安机关依照前款规定执行以正在被执行行政拘留处罚、遇有参加升学考试、子女出生、近亲属病危、近亲属死亡或者等字所指其他情形之一（逐项独立入参）、被拘留人或者其近亲属申请出所、且前款规定条件已满足为合取条件，前款条件为带条款限定的外部事实；出所时间不计入拘留期限以被拘留人出所为门控，与前项互不污染。引文两句分属镜像规范层两项规范、逐句子串拼合。等字所指其他情形的范围待法学复核。"
     externalFacts := ["是否正在被执行行政拘留处罚", "是否遇有参加升学考试情形", "是否遇有子女出生情形", "是否遇有近亲属病危情形", "是否遇有近亲属死亡情形", "是否遇有等字所指其他情形", "被拘留人或者其近亲属是否申请出所", "前款规定条件是否已满足", "被拘留人是否出所"] },
   fun currentlyDetained entranceExam childBirth relativeCritical relativeDeath otherCircumstance releaseApplied priorParagraphConditionsMet outOfDetention => ⟨(currentlyDetained.and (((((entranceExam.or childBirth).or relativeCritical).or relativeDeath).or otherCircumstance).and (releaseApplied.and priorParagraphConditionsMet))), outOfDetention, .negated, .negated⟩⟩

theorem article126Paragraph2_established :
    article126Paragraph2.expected .established .negated .established .negated .negated .negated .established .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article126Paragraph2.expected .established .established .negated .negated .negated .negated .established .negated .established = ⟨.negated, .established, .negated, .negated⟩ ∧
    article126Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ := by
  decide

theorem article126Paragraph2_gates :
    (article126Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article126Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article126Paragraph2_characterization (currentlyDetained : FactStatus) (entranceExam : FactStatus) (childBirth : FactStatus) (relativeCritical : FactStatus) (relativeDeath : FactStatus) (otherCircumstance : FactStatus) (releaseApplied : FactStatus) (priorParagraphConditionsMet : FactStatus) (outOfDetention : FactStatus) :
    (article126Paragraph2.expected currentlyDetained entranceExam childBirth relativeCritical relativeDeath otherCircumstance releaseApplied priorParagraphConditionsMet outOfDetention).first = (currentlyDetained.and (((((entranceExam.or childBirth).or relativeCritical).or relativeDeath).or otherCircumstance).and (releaseApplied.and priorParagraphConditionsMet))) ∧
    (article126Paragraph2.expected currentlyDetained entranceExam childBirth relativeCritical relativeDeath otherCircumstance releaseApplied priorParagraphConditionsMet outOfDetention).second = outOfDetention :=
  ⟨rfl, rfl⟩

@[legal_model] def article127 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 127, "1"⟩, "担保人应当符合下列条件："⟩
     methods := [.literal]
     conclusion := "担保人应当符合下列条件："
     scopeNote := "只核第127条担保人资格：与本案无牵连、享有政治权利、人身自由未受到限制、在当地有常住户口、在当地有固定住所、有能力履行担保义务六项逐项独立入参、全部确立时资格确立，任一项否定则资格否定，任一项未定而其余确立时资格未定。引文止于冒号、条件列举未见于镜像规范层原文，六项条件据镜像规范层定义字段逐项入参并在此披露，不补造引文。"
     externalFacts := ["担保人是否与本案无牵连", "担保人是否享有政治权利", "担保人人身自由是否未受到限制", "担保人是否在当地有常住户口", "担保人是否在当地有固定住所", "担保人是否有能力履行担保义务"] },
   fun noConnectionToCase politicalRightsHeld personalFreedomUnrestricted localPermanentResidenceRegistration localFixedResidence ableToPerformGuarantee => ⟨(noConnectionToCase.and (politicalRightsHeld.and (personalFreedomUnrestricted.and (localPermanentResidenceRegistration.and (localFixedResidence.and ableToPerformGuarantee))))), .negated, .negated, .negated⟩⟩

theorem article127_established :
    article127.expected .established .established .established .established .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article127.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article127.expected .established .established .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article127.expected .established .established .established .established .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article127.expected .established .established .established .established .undetermined .established = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article127.expected .established .established .established .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article127.expected .established .established .established .undetermined .established .established = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article127_gates :
    (article127.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article127.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article127_characterization (noConnectionToCase : FactStatus) (politicalRightsHeld : FactStatus) (personalFreedomUnrestricted : FactStatus) (localPermanentResidenceRegistration : FactStatus) (localFixedResidence : FactStatus) (ableToPerformGuarantee : FactStatus) :
    (article127.expected noConnectionToCase politicalRightsHeld personalFreedomUnrestricted localPermanentResidenceRegistration localFixedResidence ableToPerformGuarantee).first = (noConnectionToCase.and (politicalRightsHeld.and (personalFreedomUnrestricted.and (localPermanentResidenceRegistration.and (localFixedResidence.and ableToPerformGuarantee))))) :=
  rfl

@[legal_model] def article128Paragraph1 :
    LegalModel (FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 128, "1"⟩, "担保人应当保证被担保人不逃避行政拘留处罚的执行。"⟩
     methods := [.literal]
     conclusion := "担保人应当保证被担保人不逃避行政拘留处罚的执行。"
     scopeNote := "只核第128条第1款担保义务：以主体为担保人为门控，应当保证被担保人不逃避行政拘留处罚的执行；担保人身份未定时义务项未定，不塌陷为否定。"
     externalFacts := ["主体是否为担保人"] },
   fun isGuarantor => ⟨isGuarantor, .negated, .negated, .negated⟩⟩

theorem article128Paragraph1_established :
    article128Paragraph1.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article128Paragraph1.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article128Paragraph1_gates :
    (article128Paragraph1.expected .undetermined).first = .undetermined ∧
    (article128Paragraph1.expected .negated).first = .negated := by
  decide

theorem article128Paragraph1_characterization (isGuarantor : FactStatus) :
    (article128Paragraph1.expected isGuarantor).first = isGuarantor :=
  rfl

@[legal_model] def article128Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 128, "2"⟩, "担保人不履行担保义务，致使被担保人逃避行政拘留处罚的执行的，处三千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "担保人不履行担保义务，致使被担保人逃避行政拘留处罚的执行的，处三千元以下罚款。"
     scopeNote := "只核第128条第2款对担保人处三千元以下罚款：以主体为担保人、不履行担保义务、致使被担保人逃避行政拘留处罚的执行为合取条件，并核对拟处罚款不超过三千元（以整数分计、三千元即300000分、含本数）；拟处罚款超过三千元时否定只表示该金额超出本款上限、不表示罚款责任整体不成立。"
     externalFacts := ["主体是否为担保人", "担保人是否不履行担保义务", "是否致使被担保人逃避行政拘留处罚的执行", "拟处罚款金额（整数分）"] },
   fun isGuarantor guaranteeObligationBreached causedGuaranteedEscape fineCents => ⟨(((isGuarantor.and guaranteeObligationBreached).and causedGuaranteedEscape).and (if fineCents ≤ 300000 then FactStatus.established else FactStatus.negated)), .negated, .negated, .negated⟩⟩

theorem article128Paragraph2_established :
    article128Paragraph2.expected .established .established .established 300000 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article128Paragraph2.expected .established .established .established 300001 = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article128Paragraph2.expected .undetermined .established .established 0 = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article128Paragraph2_gates :
    (article128Paragraph2.expected .undetermined .undetermined .undetermined 0).first = .undetermined ∧
    (article128Paragraph2.expected .negated .negated .negated 0).first = .negated := by
  decide

theorem article128Paragraph2_characterization (isGuarantor : FactStatus) (guaranteeObligationBreached : FactStatus) (causedGuaranteedEscape : FactStatus) (fineCents : Nat) :
    (article128Paragraph2.expected isGuarantor guaranteeObligationBreached causedGuaranteedEscape fineCents).first = (((isGuarantor.and guaranteeObligationBreached).and causedGuaranteedEscape).and (if fineCents ≤ 300000 then FactStatus.established else FactStatus.negated)) :=
  rfl

@[legal_model] def article129 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 129, "1"⟩, "被决定给予行政拘留处罚的人交纳保证金，暂缓行政拘留或者出所后，逃避行政拘留处罚的执行的，保证金予以没收并上缴国库，已经作出的行政拘留决定仍应执行。"⟩
     methods := [.literal]
     conclusion := "被决定给予行政拘留处罚的人交纳保证金，暂缓行政拘留或者出所后，逃避行政拘留处罚的执行的，保证金予以没收并上缴国库，已经作出的行政拘留决定仍应执行。"
     scopeNote := "只核第129条两项处置：保证金予以没收并上缴国库与已经作出的行政拘留决定仍应执行，均以被决定给予行政拘留处罚的人交纳保证金、暂缓行政拘留后或者出所后（逐项独立入参）、逃避行政拘留处罚的执行为合取门控；任一合取项未定而其余确立时两项均未定。"
     externalFacts := ["被决定给予行政拘留处罚的人是否交纳保证金", "是否在暂缓行政拘留后", "是否在出所后", "是否逃避行政拘留处罚的执行"] },
   fun bondPaid afterDetentionSuspension afterReleaseFromDetention escapedDetentionExecution => ⟨((bondPaid.and (afterDetentionSuspension.or afterReleaseFromDetention)).and escapedDetentionExecution), ((bondPaid.and (afterDetentionSuspension.or afterReleaseFromDetention)).and escapedDetentionExecution), .negated, .negated⟩⟩

theorem article129_established :
    article129.expected .established .undetermined .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article129.expected .established .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article129.expected .undetermined .established .negated .established = ⟨.undetermined, .undetermined, .negated, .negated⟩ := by
  decide

theorem article129_gates :
    (article129.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article129.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article129_characterization (bondPaid : FactStatus) (afterDetentionSuspension : FactStatus) (afterReleaseFromDetention : FactStatus) (escapedDetentionExecution : FactStatus) :
    (article129.expected bondPaid afterDetentionSuspension afterReleaseFromDetention escapedDetentionExecution).first = ((bondPaid.and (afterDetentionSuspension.or afterReleaseFromDetention)).and escapedDetentionExecution) ∧
    (article129.expected bondPaid afterDetentionSuspension afterReleaseFromDetention escapedDetentionExecution).second = ((bondPaid.and (afterDetentionSuspension.or afterReleaseFromDetention)).and escapedDetentionExecution) :=
  ⟨rfl, rfl⟩

@[legal_model] def article130 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ExecutionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 130, "1"⟩, "行政拘留的处罚决定被撤销，行政拘留处罚开始执行，或者出所后继续执行的，公安机关收取的保证金应当及时退还交纳人。"⟩
     methods := [.literal]
     conclusion := "行政拘留的处罚决定被撤销，行政拘留处罚开始执行，或者出所后继续执行的，公安机关收取的保证金应当及时退还交纳人。"
     scopeNote := "只核第130条保证金及时退还交纳人：以公安机关已收取保证金为前提，并合取行政拘留的处罚决定被撤销、行政拘留处罚开始执行、出所后继续执行三者之一（逐项独立入参）；任一情形确立时退还义务确立，其余情形未定不污染。及时的时限认定待法学复核。"
     externalFacts := ["公安机关是否已收取保证金", "行政拘留的处罚决定是否被撤销", "行政拘留处罚是否开始执行", "是否出所后继续执行"] },
   fun bondCollectedByOrgan detentionDecisionRevoked detentionExecutionStarted continuedAfterRelease => ⟨(bondCollectedByOrgan.and ((detentionDecisionRevoked.or detentionExecutionStarted).or continuedAfterRelease)), .negated, .negated, .negated⟩⟩

theorem article130_established :
    article130.expected .established .undetermined .negated .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article130.expected .established .negated .negated .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article130.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article130_gates :
    (article130.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article130.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article130_characterization (bondCollectedByOrgan : FactStatus) (detentionDecisionRevoked : FactStatus) (detentionExecutionStarted : FactStatus) (continuedAfterRelease : FactStatus) :
    (article130.expected bondCollectedByOrgan detentionDecisionRevoked detentionExecutionStarted continuedAfterRelease).first = (bondCollectedByOrgan.and ((detentionDecisionRevoked.or detentionExecutionStarted).or continuedAfterRelease)) :=
  rfl

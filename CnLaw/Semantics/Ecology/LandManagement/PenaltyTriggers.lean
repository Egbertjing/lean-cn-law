import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国土地管理法》第74、75、76、77、78、79、80、81、82、84条 · 法律责任触发与处置分流

2019年8月26日修正、2020年1月1日起施行本（版本键2020-01-01，
与仓库镜像施行日期一致），全法共87条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Ecology.S006）。

本专题只核十条：第74条非法转让土地的没收、拆除或者没收
建筑物、罚款、处分与刑事责任；第75条破坏耕地种植条件与
土地荒漠化、盐渍化的改正治理、罚款与刑事责任；第76条拒不
履行土地复垦义务的两阶段处置；第77条非法占用土地的退还、
拆除或者没收建筑物、罚款、处分、刑事责任与多占论处；第78条
农村村民非法占用土地建住宅的退还、拆除与多占论处；第79条
拒不归还非法批准使用土地的论处与非法批准征收、使用土地的
赔偿责任；第80条侵占、挪用征地补偿费用的刑事责任与处分
分流；第81条拒不交还国有土地等情形的交还与罚款；第82条
集体土地违法用于非农业建设等的改正、没收与罚款；第84条
主管部门工作人员玩忽职守、滥用职权、徇私舞弊的刑事责任与
处分分流。既有登记第83条不重证，第73条镜像首句不完整、
第85、86条适用与规划衔接、第87条施行不在本专题内，施行
条款不另写本地日期比较。

本法罚则多只规定可以并处罚款、处以罚款而不定幅度，本专题
只核处罚触发不虚构金额区间。并列行为、并列主体、并列处置
逐项独立入参；构成犯罪等附加事实未定时只影响依赖该事实的
结论，尚不构成犯罪以构成犯罪被否定为前提，未定不塌陷为
否定，强三值析取中任一分支确立时结论即确立。多项结论依次
对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Ecology.LandManagement.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 一项触发结论，见各模型结论与范围说明。 -/
@[legal_model] structure TriggerSingle where
  firstTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 三项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 六项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerSix where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  sixthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定确证条件，供尚不构成犯罪分流的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]


@[legal_model] def article74 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerSix) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 74 "1"
        "买卖或者以其他形式非法转让土地的，由县级以上人民政府自然资源主管部门没收违法所得；对违反土地利用总体规划擅自将农用地改为建设用地的，限期拆除在非法转让的土地上新建的建筑物和其他设施，恢复土地原状，对符合土地利用总体规划的，没收在非法转让的土地上新建的建筑物和其他设施；可以并处罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "买卖或者以其他形式非法转让土地时，触发没收违法所得、可以并处罚款与对直接负责的主管人员和其他直接责任人员依法给予处分；违反土地利用总体规划擅自将农用地改为建设用地的，另触发限期拆除新建建筑物和其他设施、恢复土地原状，符合土地利用总体规划的，另触发没收新建建筑物和其他设施；该行为构成犯罪的，另触发依法追究刑事责任。"
     scopeNote := "只核第74条没收违法所得、限期拆除并恢复土地原状、没收新建建筑物和其他设施、可以并处罚款、依法给予处分、依法追究刑事责任六项触发，依次为第一至第六项结论；非法转让、违反规划擅自将农用地改为建设用地、符合规划、构成犯罪逐项独立入参，违反规划与符合规划两路处置不预设互斥，罚款幅度条文未定不在本结论内。"
     externalFacts := ["是否买卖或者以其他形式非法转让土地", "是否违反土地利用总体规划擅自将农用地改为建设用地", "是否符合土地利用总体规划", "买卖或者以其他形式非法转让土地是否构成犯罪"] },
   fun illegalTransfer violatesPlanFarmlandConversion conformsToPlan crimeConstituted =>
     ⟨illegalTransfer, (illegalTransfer.and violatesPlanFarmlandConversion), (illegalTransfer.and conformsToPlan), illegalTransfer, illegalTransfer, (illegalTransfer.and crimeConstituted)⟩⟩

theorem article74_established :
    (article74.expected .established .established .established .established).firstTrigger = .established ∧
      (article74.expected .established .established .established .established).secondTrigger = .established ∧
      (article74.expected .established .established .established .established).thirdTrigger = .established ∧
      (article74.expected .established .established .established .established).fourthTrigger = .established ∧
      (article74.expected .established .established .established .established).fifthTrigger = .established ∧
      (article74.expected .established .established .established .established).sixthTrigger = .established := by
  decide

theorem article74_gates :
    (article74.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article74.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article74.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article74.expected .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article74.expected .undetermined .undetermined .undetermined .undetermined).fifthTrigger = .undetermined ∧
      (article74.expected .undetermined .undetermined .undetermined .undetermined).sixthTrigger = .undetermined ∧
      (article74.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article74.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article74.expected .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article74.expected .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article74.expected .negated .negated .negated .negated).fifthTrigger = .negated ∧
      (article74.expected .negated .negated .negated .negated).sixthTrigger = .negated := by
  decide

theorem article74_characterization (illegalTransfer : FactStatus) (violatesPlanFarmlandConversion : FactStatus) (conformsToPlan : FactStatus) (crimeConstituted : FactStatus) :
    ((article74.expected illegalTransfer violatesPlanFarmlandConversion conformsToPlan crimeConstituted).firstTrigger = .established ↔
        illegalTransfer = .established) ∧
      ((article74.expected illegalTransfer violatesPlanFarmlandConversion conformsToPlan crimeConstituted).secondTrigger = .established ↔
        (illegalTransfer = .established ∧ violatesPlanFarmlandConversion = .established)) ∧
      ((article74.expected illegalTransfer violatesPlanFarmlandConversion conformsToPlan crimeConstituted).thirdTrigger = .established ↔
        (illegalTransfer = .established ∧ conformsToPlan = .established)) ∧
      ((article74.expected illegalTransfer violatesPlanFarmlandConversion conformsToPlan crimeConstituted).fourthTrigger = .established ↔
        illegalTransfer = .established) ∧
      ((article74.expected illegalTransfer violatesPlanFarmlandConversion conformsToPlan crimeConstituted).fifthTrigger = .established ↔
        illegalTransfer = .established) ∧
      ((article74.expected illegalTransfer violatesPlanFarmlandConversion conformsToPlan crimeConstituted).sixthTrigger = .established ↔
        (illegalTransfer = .established ∧ crimeConstituted = .established)) := by
  simp [article74, factStatus_and_established_iff]

@[legal_model] def article75 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 75 "1"
        "违反本法规定，占用耕地建窑、建坟或者擅自在耕地上建房、挖砂、采石、采矿、取土等，破坏种植条件的，或者因开发土地造成土地荒漠化、盐渍化的，由县级以上人民政府自然资源主管部门、农业农村主管部门等按照职责责令限期改正或者治理，可以并处罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "占用耕地建窑、建坟或者擅自在耕地上建房、挖砂、采石、采矿、取土等并破坏种植条件，或者因开发土地造成土地荒漠化、盐渍化时，触发责令限期改正或者治理与可以并处罚款；该行为构成犯罪的，另触发依法追究刑事责任。"
     scopeNote := "只核第75条责令限期改正或者治理、可以并处罚款、依法追究刑事责任三项触发，依次为第一至第三项结论；建窑、建坟、建房、挖砂、采石、采矿、取土逐项独立入参并与破坏种植条件合取，荒漠化与盐渍化为并列独立触发情形，罚款幅度条文未定不在本结论内。"
     externalFacts := ["是否占用耕地建窑", "是否占用耕地建坟", "是否擅自在耕地上建房", "是否擅自在耕地上挖砂", "是否擅自在耕地上采石", "是否擅自在耕地上采矿", "是否擅自在耕地上取土", "是否破坏种植条件", "是否因开发土地造成土地荒漠化", "是否因开发土地造成土地盐渍化", "第75条所列行为是否构成犯罪"] },
   fun kilnOnCultivatedLand graveOnCultivatedLand houseOnCultivatedLand sandDiggingOnCultivatedLand stoneQuarryingOnCultivatedLand miningOnCultivatedLand soilTakingOnCultivatedLand destroysPlantingConditions desertificationFromDevelopment salinizationFromDevelopment crimeConstituted =>
     ⟨(((((((((kilnOnCultivatedLand.or graveOnCultivatedLand).or houseOnCultivatedLand).or sandDiggingOnCultivatedLand).or stoneQuarryingOnCultivatedLand).or miningOnCultivatedLand).or soilTakingOnCultivatedLand).and destroysPlantingConditions).or desertificationFromDevelopment).or salinizationFromDevelopment), (((((((((kilnOnCultivatedLand.or graveOnCultivatedLand).or houseOnCultivatedLand).or sandDiggingOnCultivatedLand).or stoneQuarryingOnCultivatedLand).or miningOnCultivatedLand).or soilTakingOnCultivatedLand).and destroysPlantingConditions).or desertificationFromDevelopment).or salinizationFromDevelopment), ((((((((((kilnOnCultivatedLand.or graveOnCultivatedLand).or houseOnCultivatedLand).or sandDiggingOnCultivatedLand).or stoneQuarryingOnCultivatedLand).or miningOnCultivatedLand).or soilTakingOnCultivatedLand).and destroysPlantingConditions).or desertificationFromDevelopment).or salinizationFromDevelopment).and crimeConstituted)⟩⟩

theorem article75_established :
    (article75.expected .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article75.expected .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article75.expected .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article75_gates :
    (article75.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article75.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article75.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article75.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article75.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article75.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article75_characterization (kilnOnCultivatedLand : FactStatus) (graveOnCultivatedLand : FactStatus) (houseOnCultivatedLand : FactStatus) (sandDiggingOnCultivatedLand : FactStatus) (stoneQuarryingOnCultivatedLand : FactStatus) (miningOnCultivatedLand : FactStatus) (soilTakingOnCultivatedLand : FactStatus) (destroysPlantingConditions : FactStatus) (desertificationFromDevelopment : FactStatus) (salinizationFromDevelopment : FactStatus) (crimeConstituted : FactStatus) :
    ((article75.expected kilnOnCultivatedLand graveOnCultivatedLand houseOnCultivatedLand sandDiggingOnCultivatedLand stoneQuarryingOnCultivatedLand miningOnCultivatedLand soilTakingOnCultivatedLand destroysPlantingConditions desertificationFromDevelopment salinizationFromDevelopment crimeConstituted).firstTrigger = .established ↔
        (((((((((kilnOnCultivatedLand = .established ∨ graveOnCultivatedLand = .established) ∨ houseOnCultivatedLand = .established) ∨ sandDiggingOnCultivatedLand = .established) ∨ stoneQuarryingOnCultivatedLand = .established) ∨ miningOnCultivatedLand = .established) ∨ soilTakingOnCultivatedLand = .established) ∧ destroysPlantingConditions = .established) ∨ desertificationFromDevelopment = .established) ∨ salinizationFromDevelopment = .established)) ∧
      ((article75.expected kilnOnCultivatedLand graveOnCultivatedLand houseOnCultivatedLand sandDiggingOnCultivatedLand stoneQuarryingOnCultivatedLand miningOnCultivatedLand soilTakingOnCultivatedLand destroysPlantingConditions desertificationFromDevelopment salinizationFromDevelopment crimeConstituted).secondTrigger = .established ↔
        (((((((((kilnOnCultivatedLand = .established ∨ graveOnCultivatedLand = .established) ∨ houseOnCultivatedLand = .established) ∨ sandDiggingOnCultivatedLand = .established) ∨ stoneQuarryingOnCultivatedLand = .established) ∨ miningOnCultivatedLand = .established) ∨ soilTakingOnCultivatedLand = .established) ∧ destroysPlantingConditions = .established) ∨ desertificationFromDevelopment = .established) ∨ salinizationFromDevelopment = .established)) ∧
      ((article75.expected kilnOnCultivatedLand graveOnCultivatedLand houseOnCultivatedLand sandDiggingOnCultivatedLand stoneQuarryingOnCultivatedLand miningOnCultivatedLand soilTakingOnCultivatedLand destroysPlantingConditions desertificationFromDevelopment salinizationFromDevelopment crimeConstituted).thirdTrigger = .established ↔
        ((((((((((kilnOnCultivatedLand = .established ∨ graveOnCultivatedLand = .established) ∨ houseOnCultivatedLand = .established) ∨ sandDiggingOnCultivatedLand = .established) ∨ stoneQuarryingOnCultivatedLand = .established) ∨ miningOnCultivatedLand = .established) ∨ soilTakingOnCultivatedLand = .established) ∧ destroysPlantingConditions = .established) ∨ desertificationFromDevelopment = .established) ∨ salinizationFromDevelopment = .established) ∧ crimeConstituted = .established)) := by
  simp [article75, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article76 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 76 "1"
        "违反本法规定，拒不履行土地复垦义务的，由县级以上人民政府自然资源主管部门责令限期改正；逾期不改正的，责令缴纳复垦费，专项用于土地复垦，可以处以罚款。"
     methods := [.literal]
     conclusion := "拒不履行土地复垦义务时，触发责令限期改正；逾期不改正的，另触发责令缴纳复垦费与可以处以罚款。"
     scopeNote := "只核第76条责令限期改正、责令缴纳复垦费、可以处以罚款三项触发，依次为第一至第三项结论；拒不履行复垦义务与逾期不改正逐项独立入参并合取第二阶段处置，复垦费与罚款金额条文未定不在本结论内。"
     externalFacts := ["是否拒不履行土地复垦义务", "是否逾期不改正"] },
   fun refusesReclamationDuty overdueWithoutCorrection =>
     ⟨refusesReclamationDuty, (refusesReclamationDuty.and overdueWithoutCorrection), (refusesReclamationDuty.and overdueWithoutCorrection)⟩⟩

theorem article76_established :
    (article76.expected .established .established).firstTrigger = .established ∧
      (article76.expected .established .established).secondTrigger = .established ∧
      (article76.expected .established .established).thirdTrigger = .established := by
  decide

theorem article76_gates :
    (article76.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article76.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article76.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article76.expected .negated .negated).firstTrigger = .negated ∧
      (article76.expected .negated .negated).secondTrigger = .negated ∧
      (article76.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article76_characterization (refusesReclamationDuty : FactStatus) (overdueWithoutCorrection : FactStatus) :
    ((article76.expected refusesReclamationDuty overdueWithoutCorrection).firstTrigger = .established ↔
        refusesReclamationDuty = .established) ∧
      ((article76.expected refusesReclamationDuty overdueWithoutCorrection).secondTrigger = .established ↔
        (refusesReclamationDuty = .established ∧ overdueWithoutCorrection = .established)) ∧
      ((article76.expected refusesReclamationDuty overdueWithoutCorrection).thirdTrigger = .established ↔
        (refusesReclamationDuty = .established ∧ overdueWithoutCorrection = .established)) := by
  simp [article76, factStatus_and_established_iff]

@[legal_model] def article77Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSix) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 77 "1"
        "未经批准或者采取欺骗手段骗取批准，非法占用土地的，由县级以上人民政府自然资源主管部门责令退还非法占用的土地，对违反土地利用总体规划擅自将农用地改为建设用地的，限期拆除在非法占用的土地上新建的建筑物和其他设施，恢复土地原状，对符合土地利用总体规划的，没收在非法占用的土地上新建的建筑物和其他设施，可以并处罚款；对非法占用土地单位的直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "未经批准或者采取欺骗手段骗取批准非法占用土地时，触发责令退还非法占用的土地、可以并处罚款与对非法占用土地单位的直接负责的主管人员和其他直接责任人员依法给予处分；违反土地利用总体规划擅自将农用地改为建设用地的，另触发限期拆除新建建筑物和其他设施、恢复土地原状，符合土地利用总体规划的，另触发没收新建建筑物和其他设施；该行为构成犯罪的，另触发依法追究刑事责任。"
     scopeNote := "只核第77条第1款责令退还土地、限期拆除并恢复土地原状、没收新建建筑物和其他设施、可以并处罚款、依法给予处分、依法追究刑事责任六项触发，依次为第一至第六项结论；未经批准与欺骗骗取批准为并列独立入参并与非法占用土地合取，违反规划与符合规划逐项独立入参且不预设互斥，罚款幅度条文未定不在本结论内。"
     externalFacts := ["是否未经批准", "是否采取欺骗手段骗取批准", "是否非法占用土地", "是否违反土地利用总体规划擅自将农用地改为建设用地", "是否符合土地利用总体规划", "非法占用土地是否构成犯罪"] },
   fun withoutApproval fraudulentlyObtainedApproval illegalOccupation violatesPlanFarmlandConversion conformsToPlan crimeConstituted =>
     ⟨((withoutApproval.or fraudulentlyObtainedApproval).and illegalOccupation), (((withoutApproval.or fraudulentlyObtainedApproval).and illegalOccupation).and violatesPlanFarmlandConversion), (((withoutApproval.or fraudulentlyObtainedApproval).and illegalOccupation).and conformsToPlan), ((withoutApproval.or fraudulentlyObtainedApproval).and illegalOccupation), ((withoutApproval.or fraudulentlyObtainedApproval).and illegalOccupation), (((withoutApproval.or fraudulentlyObtainedApproval).and illegalOccupation).and crimeConstituted)⟩⟩

theorem article77Paragraph1_established :
    (article77Paragraph1.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article77Paragraph1.expected .established .established .established .established .established .established).secondTrigger = .established ∧
      (article77Paragraph1.expected .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article77Paragraph1.expected .established .established .established .established .established .established).fourthTrigger = .established ∧
      (article77Paragraph1.expected .established .established .established .established .established .established).fifthTrigger = .established ∧
      (article77Paragraph1.expected .established .established .established .established .established .established).sixthTrigger = .established := by
  decide

theorem article77Paragraph1_gates :
    (article77Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article77Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article77Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article77Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article77Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fifthTrigger = .undetermined ∧
      (article77Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).sixthTrigger = .undetermined ∧
      (article77Paragraph1.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article77Paragraph1.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article77Paragraph1.expected .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article77Paragraph1.expected .negated .negated .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article77Paragraph1.expected .negated .negated .negated .negated .negated .negated).fifthTrigger = .negated ∧
      (article77Paragraph1.expected .negated .negated .negated .negated .negated .negated).sixthTrigger = .negated := by
  decide

theorem article77Paragraph1_characterization (withoutApproval : FactStatus) (fraudulentlyObtainedApproval : FactStatus) (illegalOccupation : FactStatus) (violatesPlanFarmlandConversion : FactStatus) (conformsToPlan : FactStatus) (crimeConstituted : FactStatus) :
    ((article77Paragraph1.expected withoutApproval fraudulentlyObtainedApproval illegalOccupation violatesPlanFarmlandConversion conformsToPlan crimeConstituted).firstTrigger = .established ↔
        ((withoutApproval = .established ∨ fraudulentlyObtainedApproval = .established) ∧ illegalOccupation = .established)) ∧
      ((article77Paragraph1.expected withoutApproval fraudulentlyObtainedApproval illegalOccupation violatesPlanFarmlandConversion conformsToPlan crimeConstituted).secondTrigger = .established ↔
        (((withoutApproval = .established ∨ fraudulentlyObtainedApproval = .established) ∧ illegalOccupation = .established) ∧ violatesPlanFarmlandConversion = .established)) ∧
      ((article77Paragraph1.expected withoutApproval fraudulentlyObtainedApproval illegalOccupation violatesPlanFarmlandConversion conformsToPlan crimeConstituted).thirdTrigger = .established ↔
        (((withoutApproval = .established ∨ fraudulentlyObtainedApproval = .established) ∧ illegalOccupation = .established) ∧ conformsToPlan = .established)) ∧
      ((article77Paragraph1.expected withoutApproval fraudulentlyObtainedApproval illegalOccupation violatesPlanFarmlandConversion conformsToPlan crimeConstituted).fourthTrigger = .established ↔
        ((withoutApproval = .established ∨ fraudulentlyObtainedApproval = .established) ∧ illegalOccupation = .established)) ∧
      ((article77Paragraph1.expected withoutApproval fraudulentlyObtainedApproval illegalOccupation violatesPlanFarmlandConversion conformsToPlan crimeConstituted).fifthTrigger = .established ↔
        ((withoutApproval = .established ∨ fraudulentlyObtainedApproval = .established) ∧ illegalOccupation = .established)) ∧
      ((article77Paragraph1.expected withoutApproval fraudulentlyObtainedApproval illegalOccupation violatesPlanFarmlandConversion conformsToPlan crimeConstituted).sixthTrigger = .established ↔
        (((withoutApproval = .established ∨ fraudulentlyObtainedApproval = .established) ∧ illegalOccupation = .established) ∧ crimeConstituted = .established)) := by
  simp [article77Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article77Paragraph2 :
    LegalModel (FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 77 "2"
        "超过批准的数量占用土地，多占的土地以非法占用土地论处。"
     methods := [.literal]
     conclusion := "超过批准的数量占用土地时，触发多占的土地以非法占用土地论处。"
     scopeNote := "只核第77条第2款多占的土地以非法占用土地论处一项触发；超过批准的数量占用土地为入参，批准数量的核定不在本结论内。"
     externalFacts := ["是否超过批准的数量占用土地"] },
   fun exceedsApprovedQuantity =>
     ⟨exceedsApprovedQuantity⟩⟩

theorem article77Paragraph2_established :
    (article77Paragraph2.expected .established).firstTrigger = .established := by
  decide

theorem article77Paragraph2_gates :
    (article77Paragraph2.expected .undetermined).firstTrigger = .undetermined ∧
      (article77Paragraph2.expected .negated).firstTrigger = .negated := by
  decide

theorem article77Paragraph2_characterization (exceedsApprovedQuantity : FactStatus) :
    ((article77Paragraph2.expected exceedsApprovedQuantity).firstTrigger = .established ↔
        exceedsApprovedQuantity = .established) := by
  simp [article77Paragraph2]

@[legal_model] def article78Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 78 "1"
        "农村村民未经批准或者采取欺骗手段骗取批准，非法占用土地建住宅的，由县级以上人民政府农业农村主管部门责令退还非法占用的土地，限期拆除在非法占用的土地上新建的房屋。"
     methods := [.literal]
     conclusion := "农村村民未经批准或者采取欺骗手段骗取批准，非法占用土地建住宅时，触发责令退还非法占用的土地与限期拆除新建的房屋。"
     scopeNote := "只核第78条第1款责令退还土地、限期拆除新建房屋两项触发，依次为第一、第二项结论；农村村民主体、未经批准、欺骗骗取批准、非法占用土地建住宅逐项独立入参，未经批准与欺骗骗取批准为并列情形。"
     externalFacts := ["主体是否为农村村民", "是否未经批准", "是否采取欺骗手段骗取批准", "是否非法占用土地建住宅"] },
   fun ruralVillager withoutApproval fraudulentlyObtainedApproval illegalOccupationForHousing =>
     ⟨((ruralVillager.and (withoutApproval.or fraudulentlyObtainedApproval)).and illegalOccupationForHousing), ((ruralVillager.and (withoutApproval.or fraudulentlyObtainedApproval)).and illegalOccupationForHousing)⟩⟩

theorem article78Paragraph1_established :
    (article78Paragraph1.expected .established .established .established .established).firstTrigger = .established ∧
      (article78Paragraph1.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article78Paragraph1_gates :
    (article78Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article78Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article78Paragraph1.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article78Paragraph1.expected .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article78Paragraph1_characterization (ruralVillager : FactStatus) (withoutApproval : FactStatus) (fraudulentlyObtainedApproval : FactStatus) (illegalOccupationForHousing : FactStatus) :
    ((article78Paragraph1.expected ruralVillager withoutApproval fraudulentlyObtainedApproval illegalOccupationForHousing).firstTrigger = .established ↔
        ((ruralVillager = .established ∧ (withoutApproval = .established ∨ fraudulentlyObtainedApproval = .established)) ∧ illegalOccupationForHousing = .established)) ∧
      ((article78Paragraph1.expected ruralVillager withoutApproval fraudulentlyObtainedApproval illegalOccupationForHousing).secondTrigger = .established ↔
        ((ruralVillager = .established ∧ (withoutApproval = .established ∨ fraudulentlyObtainedApproval = .established)) ∧ illegalOccupationForHousing = .established)) := by
  simp [article78Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article78Paragraph2 :
    LegalModel (FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 78 "2"
        "超过省、自治区、直辖市规定的标准，多占的土地以非法占用土地论处。"
     methods := [.literal]
     conclusion := "超过省、自治区、直辖市规定的标准时，触发多占的土地以非法占用土地论处。"
     scopeNote := "只核第78条第2款多占的土地以非法占用土地论处一项触发；超过省、自治区、直辖市规定的标准为入参，具体标准不在本结论内。"
     externalFacts := ["是否超过省、自治区、直辖市规定的标准"] },
   fun exceedsProvincialStandard =>
     ⟨exceedsProvincialStandard⟩⟩

theorem article78Paragraph2_established :
    (article78Paragraph2.expected .established).firstTrigger = .established := by
  decide

theorem article78Paragraph2_gates :
    (article78Paragraph2.expected .undetermined).firstTrigger = .undetermined ∧
      (article78Paragraph2.expected .negated).firstTrigger = .negated := by
  decide

theorem article78Paragraph2_characterization (exceedsProvincialStandard : FactStatus) :
    ((article78Paragraph2.expected exceedsProvincialStandard).firstTrigger = .established ↔
        exceedsProvincialStandard = .established) := by
  simp [article78Paragraph2]

@[legal_model] def article79Paragraph1 :
    LegalModel (FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 79 "1"
        "非法批准、使用的土地应当收回，有关当事人拒不归还的，以非法占用土地论处。"
     methods := [.literal]
     conclusion := "非法批准、使用的土地应当收回而有关当事人拒不归还时，触发以非法占用土地论处。"
     scopeNote := "只核第79条第1款以非法占用土地论处一项触发；非法批准、使用的土地应当收回与有关当事人拒不归还逐项独立入参并合取。"
     externalFacts := ["非法批准、使用的土地是否应当收回", "有关当事人是否拒不归还"] },
   fun illegallyApprovedUsedLandToRecover refusesToReturn =>
     ⟨(illegallyApprovedUsedLandToRecover.and refusesToReturn)⟩⟩

theorem article79Paragraph1_established :
    (article79Paragraph1.expected .established .established).firstTrigger = .established := by
  decide

theorem article79Paragraph1_gates :
    (article79Paragraph1.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article79Paragraph1.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article79Paragraph1_characterization (illegallyApprovedUsedLandToRecover : FactStatus) (refusesToReturn : FactStatus) :
    ((article79Paragraph1.expected illegallyApprovedUsedLandToRecover refusesToReturn).firstTrigger = .established ↔
        (illegallyApprovedUsedLandToRecover = .established ∧ refusesToReturn = .established)) := by
  simp [article79Paragraph1, factStatus_and_established_iff]

@[legal_model] def article79Paragraph2 :
    LegalModel (FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 79 "2"
        "非法批准征收、使用土地，对当事人造成损失的，依法应当承担赔偿责任。"
     methods := [.literal]
     conclusion := "非法批准征收、使用土地并对当事人造成损失时，触发依法应当承担赔偿责任。"
     scopeNote := "只核第79条第2款依法应当承担赔偿责任一项触发；非法批准征收、使用土地与对当事人造成损失逐项独立入参并合取，赔偿金额不在本结论内。"
     externalFacts := ["是否非法批准征收、使用土地", "是否对当事人造成损失"] },
   fun illegalApprovalOfExpropriationOrUse lossCausedToParty =>
     ⟨(illegalApprovalOfExpropriationOrUse.and lossCausedToParty)⟩⟩

theorem article79Paragraph2_established :
    (article79Paragraph2.expected .established .established).firstTrigger = .established := by
  decide

theorem article79Paragraph2_gates :
    (article79Paragraph2.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article79Paragraph2.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article79Paragraph2_characterization (illegalApprovalOfExpropriationOrUse : FactStatus) (lossCausedToParty : FactStatus) :
    ((article79Paragraph2.expected illegalApprovalOfExpropriationOrUse lossCausedToParty).firstTrigger = .established ↔
        (illegalApprovalOfExpropriationOrUse = .established ∧ lossCausedToParty = .established)) := by
  simp [article79Paragraph2, factStatus_and_established_iff]

@[legal_model] def article80 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 80 "1"
        "侵占、挪用被征收土地单位的征地补偿费用和其他有关费用，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"
     methods := [.literal]
     conclusion := "侵占、挪用被征收土地单位的征地补偿费用和其他有关费用构成犯罪时，触发依法追究刑事责任；尚不构成犯罪时，触发依法给予处分。"
     scopeNote := "只核第80条依法追究刑事责任、依法给予处分两项触发，依次为第一、第二项结论；侵占、挪用逐项独立入参，构成犯罪未定时两项结论均保留未定，不把未定当作尚不构成犯罪。"
     externalFacts := ["是否侵占被征收土地单位的征地补偿费用和其他有关费用", "是否挪用被征收土地单位的征地补偿费用和其他有关费用", "侵占、挪用是否构成犯罪"] },
   fun embezzlesCompensationFees misappropriatesCompensationFees crimeConstituted =>
     ⟨((embezzlesCompensationFees.or misappropriatesCompensationFees).and crimeConstituted), ((embezzlesCompensationFees.or misappropriatesCompensationFees).and (crimeConstituted.not))⟩⟩

theorem article80_established :
    (article80.expected .established .established .established).firstTrigger = .established ∧
      (article80.expected .established .established .established).secondTrigger = .negated := by
  decide

theorem article80_gates :
    (article80.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article80.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article80.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article80.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article80_characterization (embezzlesCompensationFees : FactStatus) (misappropriatesCompensationFees : FactStatus) (crimeConstituted : FactStatus) :
    ((article80.expected embezzlesCompensationFees misappropriatesCompensationFees crimeConstituted).firstTrigger = .established ↔
        ((embezzlesCompensationFees = .established ∨ misappropriatesCompensationFees = .established) ∧ crimeConstituted = .established)) ∧
      ((article80.expected embezzlesCompensationFees misappropriatesCompensationFees crimeConstituted).secondTrigger = .established ↔
        ((embezzlesCompensationFees = .established ∨ misappropriatesCompensationFees = .established) ∧ crimeConstituted = .negated)) := by
  simp [article80, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_not_established_iff]

@[legal_model] def article81 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 81 "1"
        "依法收回国有土地使用权当事人拒不交出土地的，临时使用土地期满拒不归还的，或者不按照批准的用途使用国有土地的，由县级以上人民政府自然资源主管部门责令交还土地，处以罚款。"
     methods := [.literal]
     conclusion := "依法收回国有土地使用权当事人拒不交出土地、临时使用土地期满拒不归还，或者不按照批准的用途使用国有土地任一确立时，触发责令交还土地与处以罚款。"
     scopeNote := "只核第81条责令交还土地、处以罚款两项触发，依次为第一、第二项结论；三项并列情形逐项独立入参，罚款幅度条文未定不在本结论内。"
     externalFacts := ["依法收回国有土地使用权当事人是否拒不交出土地", "临时使用土地期满是否拒不归还", "是否不按照批准的用途使用国有土地"] },
   fun refusesToSurrenderRecoveredStateLand temporaryUseExpiredRefusesReturn usesStateLandOffApprovedPurpose =>
     ⟨((refusesToSurrenderRecoveredStateLand.or temporaryUseExpiredRefusesReturn).or usesStateLandOffApprovedPurpose), ((refusesToSurrenderRecoveredStateLand.or temporaryUseExpiredRefusesReturn).or usesStateLandOffApprovedPurpose)⟩⟩

theorem article81_established :
    (article81.expected .established .established .established).firstTrigger = .established ∧
      (article81.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article81_gates :
    (article81.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article81.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article81.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article81.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article81_characterization (refusesToSurrenderRecoveredStateLand : FactStatus) (temporaryUseExpiredRefusesReturn : FactStatus) (usesStateLandOffApprovedPurpose : FactStatus) :
    ((article81.expected refusesToSurrenderRecoveredStateLand temporaryUseExpiredRefusesReturn usesStateLandOffApprovedPurpose).firstTrigger = .established ↔
        ((refusesToSurrenderRecoveredStateLand = .established ∨ temporaryUseExpiredRefusesReturn = .established) ∨ usesStateLandOffApprovedPurpose = .established)) ∧
      ((article81.expected refusesToSurrenderRecoveredStateLand temporaryUseExpiredRefusesReturn usesStateLandOffApprovedPurpose).secondTrigger = .established ↔
        ((refusesToSurrenderRecoveredStateLand = .established ∨ temporaryUseExpiredRefusesReturn = .established) ∨ usesStateLandOffApprovedPurpose = .established)) := by
  simp [article81, factStatus_or_established_iff]

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 82 "1"
        "擅自将农民集体所有的土地通过出让、转让使用权或者出租等方式用于非农业建设，或者违反本法规定，将集体经营性建设用地通过出让、出租等方式交由单位或者个人使用的，由县级以上人民政府自然资源主管部门责令限期改正，没收违法所得，并处罚款。"
     methods := [.literal]
     conclusion := "擅自将农民集体所有的土地通过出让、转让使用权或者出租等方式用于非农业建设，或者违反本法规定将集体经营性建设用地通过出让、出租等方式交由单位或者个人使用任一确立时，触发责令限期改正、没收违法所得与并处罚款。"
     scopeNote := "只核第82条责令限期改正、没收违法所得、并处罚款三项触发，依次为第一至第三项结论；两项并列情形逐项独立入参，罚款幅度条文未定不在本结论内。"
     externalFacts := ["是否擅自将农民集体所有的土地通过出让、转让使用权或者出租等方式用于非农业建设", "是否违反本法规定将集体经营性建设用地通过出让、出租等方式交由单位或者个人使用"] },
   fun collectiveLandTransferredForNonAgriculturalConstruction collectiveCommercialConstructionLandTransferredInViolation =>
     ⟨(collectiveLandTransferredForNonAgriculturalConstruction.or collectiveCommercialConstructionLandTransferredInViolation), (collectiveLandTransferredForNonAgriculturalConstruction.or collectiveCommercialConstructionLandTransferredInViolation), (collectiveLandTransferredForNonAgriculturalConstruction.or collectiveCommercialConstructionLandTransferredInViolation)⟩⟩

theorem article82_established :
    (article82.expected .established .established).firstTrigger = .established ∧
      (article82.expected .established .established).secondTrigger = .established ∧
      (article82.expected .established .established).thirdTrigger = .established := by
  decide

theorem article82_gates :
    (article82.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article82.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article82.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article82.expected .negated .negated).firstTrigger = .negated ∧
      (article82.expected .negated .negated).secondTrigger = .negated ∧
      (article82.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article82_characterization (collectiveLandTransferredForNonAgriculturalConstruction : FactStatus) (collectiveCommercialConstructionLandTransferredInViolation : FactStatus) :
    ((article82.expected collectiveLandTransferredForNonAgriculturalConstruction collectiveCommercialConstructionLandTransferredInViolation).firstTrigger = .established ↔
        (collectiveLandTransferredForNonAgriculturalConstruction = .established ∨ collectiveCommercialConstructionLandTransferredInViolation = .established)) ∧
      ((article82.expected collectiveLandTransferredForNonAgriculturalConstruction collectiveCommercialConstructionLandTransferredInViolation).secondTrigger = .established ↔
        (collectiveLandTransferredForNonAgriculturalConstruction = .established ∨ collectiveCommercialConstructionLandTransferredInViolation = .established)) ∧
      ((article82.expected collectiveLandTransferredForNonAgriculturalConstruction collectiveCommercialConstructionLandTransferredInViolation).thirdTrigger = .established ↔
        (collectiveLandTransferredForNonAgriculturalConstruction = .established ∨ collectiveCommercialConstructionLandTransferredInViolation = .established)) := by
  simp [article82, factStatus_or_established_iff]

@[legal_model] def article84 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_07_006", "2020-01-01"⟩ 84 "1"
        "自然资源主管部门、农业农村主管部门的工作人员玩忽职守、滥用职权、徇私舞弊，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"
     methods := [.literal]
     conclusion := "自然资源主管部门、农业农村主管部门的工作人员玩忽职守、滥用职权或者徇私舞弊构成犯罪时，触发依法追究刑事责任；尚不构成犯罪时，触发依法给予处分。"
     scopeNote := "只核第84条依法追究刑事责任、依法给予处分两项触发，依次为第一、第二项结论；工作人员主体与玩忽职守、滥用职权、徇私舞弊逐项独立入参，构成犯罪未定时两项结论均保留未定，不把未定当作尚不构成犯罪。"
     externalFacts := ["主体是否为自然资源主管部门、农业农村主管部门的工作人员", "是否玩忽职守", "是否滥用职权", "是否徇私舞弊", "玩忽职守、滥用职权、徇私舞弊是否构成犯罪"] },
   fun departmentStaff derelictionOfDuty abuseOfPower favoritismAndFraud crimeConstituted =>
     ⟨((departmentStaff.and ((derelictionOfDuty.or abuseOfPower).or favoritismAndFraud)).and crimeConstituted), ((departmentStaff.and ((derelictionOfDuty.or abuseOfPower).or favoritismAndFraud)).and (crimeConstituted.not))⟩⟩

theorem article84_established :
    (article84.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article84.expected .established .established .established .established .established).secondTrigger = .negated := by
  decide

theorem article84_gates :
    (article84.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article84.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article84.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article84.expected .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article84_characterization (departmentStaff : FactStatus) (derelictionOfDuty : FactStatus) (abuseOfPower : FactStatus) (favoritismAndFraud : FactStatus) (crimeConstituted : FactStatus) :
    ((article84.expected departmentStaff derelictionOfDuty abuseOfPower favoritismAndFraud crimeConstituted).firstTrigger = .established ↔
        ((departmentStaff = .established ∧ ((derelictionOfDuty = .established ∨ abuseOfPower = .established) ∨ favoritismAndFraud = .established)) ∧ crimeConstituted = .established)) ∧
      ((article84.expected departmentStaff derelictionOfDuty abuseOfPower favoritismAndFraud crimeConstituted).secondTrigger = .established ↔
        ((departmentStaff = .established ∧ ((derelictionOfDuty = .established ∨ abuseOfPower = .established) ∨ favoritismAndFraud = .established)) ∧ crimeConstituted = .negated)) := by
  simp [article84, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_not_established_iff]


end CnLaw.Semantics.Ecology.LandManagement.PenaltyTriggers

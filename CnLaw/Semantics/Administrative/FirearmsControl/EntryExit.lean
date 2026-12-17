import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国枪支管理法》第28—38条：查验、特别管制、运输与出入境

2015-04-24 第二次修正并施行（现行有效，`cn_04_030`，全国骨架
`CnLawNational.S.Administrative.S030`）。官方来源：国家法律法规数据库
https://flk.npc.gov.cn/（核对日期 2026-12-15）。

本模块依次核验第28条查验、第29条特别管制、第30条运输许可与承运、扣留、
第31条安全运输、第32条邮寄禁令、第33条出入境许可原则、第34条外交与领事
人员携枪入境出境、第35条体育代表团、第36条其他人员、第37条携运许可、
登记与换证、第38条外国交通运输工具过境。第34条第1款出境手续与第2款不得
带出驻华机构的字面衔接作为待法学复核的候选解释并列呈现，不认定立法缺陷。

仅核对条文列明要件、程序触发和并列读法，不判断个案许可、处罚、刑事责任、
外交实践或机关内部操作。未核定事实用三值保留。既有
`FirearmsControl.Penalties` 只覆盖第43、44条，本模块不重复其内容。
所有定理防误报；不作为缺陷入库；待法学复核。
-/

namespace CnLaw.Semantics.FirearmsControl
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "三值合取吸收右侧否定，供第34条字面合规证明复用"]
private theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值合取吸收左侧否定，供第34条字面合规证明复用"]
private theorem and_negated_left (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

/-! ## 第28条：查验制度与收缴 -/

@[legal_source] def art28Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 28, "1"⟩
  quotation := "国家对枪支实行查验制度。持有枪支的单位和个人，应当在公安机关指定的时间、地点接受查验。公安机关在查验时，必须严格审查持枪单位和个人是否符合本法规定的条件，检查枪支状况及使用情况；对违法使用枪支、不符合持枪条件或者枪支应当报废的，必须收缴枪支和持枪证件。拒不接受查验的，枪支和持枪证件由公安机关收缴。"

/-- 持枪人、拒检、违法使用、不符合条件与应报废事实。 -/
@[legal_model] structure InspectionFacts where
  holdsFirearm : FactStatus
  refusesInspection : FactStatus
  unlawfulUse : FactStatus
  unqualified : FactStatus
  shouldScrap : FactStatus

/-- 返回接受查验义务的触发状态与必须收缴枪支、持枪证件的状态。 -/
@[legal_model] def assessInspection (f : InspectionFacts) : FactStatus × FactStatus :=
  let inspectionDuty := f.holdsFirearm
  let confiscation := f.holdsFirearm.and
    (((f.refusesInspection.or f.unlawfulUse).or f.unqualified).or f.shouldScrap)
  (inspectionDuty, confiscation)

@[legal_model] def inspectionRule : LegalModel (InspectionFacts → FactStatus × FactStatus) :=
  ⟨{ source := art28Text, methods := [.literal]
     conclusion := "持枪单位和个人应在指定时间、地点接受查验；拒检、违法使用、不符合持枪条件或者枪支应报废时，公安机关必须收缴枪支和持枪证件。"
     scopeNote := "只核对本条的查验义务与收缴触发，不推定实际查验已经进行、持枪证件种类或期限。"
     externalFacts := ["是否持有枪支、是否拒不接受查验、是否违法使用、是否符合持枪条件、枪支是否应当报废。"] },
   assessInspection⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inspection_iff (f : InspectionFacts) :
    ((inspectionRule.expected f).1 = .established ↔ f.holdsFirearm = .established) ∧
    ((inspectionRule.expected f).2 = .established ↔
      f.holdsFirearm = .established ∧
        (f.refusesInspection = .established ∨ f.unlawfulUse = .established ∨
          f.unqualified = .established ∨ f.shouldScrap = .established)) := by
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [inspectionRule, assessInspection, FactStatus.and_eq_established_iff, hOr, or_assoc]

example :
    let f : InspectionFacts := ⟨.established, .negated, .negated, .negated, .negated⟩
    (inspectionRule.expected f).1 = .established ∧
    (inspectionRule.expected f).2 = .negated ∧
    (inspectionRule.expected { f with refusesInspection := .established }).2 = .established := by
  simp [inspectionRule, assessInspection, FactStatus.and, FactStatus.or]

example :
    let f : InspectionFacts := ⟨.established, .undetermined, .undetermined, .negated, .negated⟩
    (inspectionRule.expected f).2 = .undetermined ∧
    (inspectionRule.expected { f with refusesInspection := .established }).2 = .established := by
  simp [inspectionRule, assessInspection, FactStatus.and, FactStatus.or]

/-! ## 第29条：局部地区集中保管等特别管制 -/

@[legal_source] def art29Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 29, "1"⟩
  quotation := "为了维护社会治安秩序的特殊需要，经国务院公安部门批准，县级以上地方各级人民政府公安机关可以对局部地区合法配备、配置的枪支采取集中保管等特别管制措施。"

/-- 特别需要、国务院公安部门批准、机关层级、局部地区与合法配备配置的枪支。 -/
@[legal_model] structure SpecialControlFacts where
  specialNeed : FactStatus
  approvedByStateCouncilPublicSecurity : FactStatus
  countyOrAboveLocalPublicSecurity : FactStatus
  localArea : FactStatus
  lawfullyEquippedOrAllocated : FactStatus

@[legal_model] def specialControlRule (f : SpecialControlFacts) : FactStatus :=
  FactStatus.all [f.specialNeed, f.approvedByStateCouncilPublicSecurity,
    f.countyOrAboveLocalPublicSecurity, f.localArea, f.lawfullyEquippedOrAllocated]

@[legal_model] def specialControlModel : LegalModel (SpecialControlFacts → FactStatus) :=
  ⟨{ source := art29Text, methods := [.literal, .systematic]
     conclusion := "五项条件同时具备时，县级以上地方公安机关可对局部地区合法配备、配置的枪支采取集中保管等特别管制措施；“可以”保留裁量，不推出必须采取。"
     scopeNote := "只核对特别管制的适用前提，不判断具体管制措施种类、期限或补偿问题。"
     externalFacts := ["特殊治安需要、国务院公安部门批准、机关层级与辖区、合法配备配置的枪支范围。"] },
   specialControlRule⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem specialControl_iff (f : SpecialControlFacts) :
    specialControlModel.expected f = .established ↔
      f.specialNeed = .established ∧
      f.approvedByStateCouncilPublicSecurity = .established ∧
      f.countyOrAboveLocalPublicSecurity = .established ∧
      f.localArea = .established ∧
      f.lawfullyEquippedOrAllocated = .established := by
  simp [specialControlModel, specialControlRule, FactStatus.all_eq_established_iff]

/-! ## 第30条：运输许可、受理机关、承运报告与扣留 -/

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 30, "1"⟩
  quotation := "任何单位或者个人未经许可，不得运输枪支。需要运输枪支的，必须向公安机关如实申报运输枪支的品种、数量和运输的路线、方式，领取枪支运输许可证件。在本省、自治区、直辖市内运输的，向运往地设区的市级人民政府公安机关申请领取枪支运输许可证件；跨省、自治区、直辖市运输的，向运往地省级人民政府公安机关申请领取枪支运输许可证件。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 30, "2"⟩
  quotation := "没有枪支运输许可证件的，任何单位和个人都不得承运，并应当立即报告所在地公安机关。"

@[legal_source] def art30p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 30, "3"⟩
  quotation := "公安机关对没有枪支运输许可证件或者没有按照枪支运输许可证件的规定运输枪支的，应当扣留运输的枪支。"

/-- 第30条第1款两句分别对应省内与跨省运输。 -/
@[legal_model, legal_non_action] inductive TransportRoute where
  | withinProvince
  | crossProvince
  deriving DecidableEq

@[legal_model] def transportRoutes : LegalModel (List TransportRoute) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "运输许可按省级行政区划内与跨省级行政区划两类分别确定受理机关。"
     scopeNote := "只区分两类路线，不判断具体起运地、途经地或运往地。" },
   [.withinProvince, .crossProvince]⟩

@[legal_model] def transportRouteMapping : LegalModel.EnumerationMapping transportRoutes where
  entries := [("本省、自治区、直辖市内运输", [.withinProvince]),
              ("跨省、自治区、直辖市运输", [.crossProvince])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第30条第1款列明的两类受理机关。 -/
@[legal_model, legal_non_action] inductive TransportAuthority where
  | destinationPrefecture
  | destinationProvince
  deriving DecidableEq

@[legal_model] def transportAuthorities : LegalModel (List TransportAuthority) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "省内运输向运往地设区的市级人民政府公安机关申请；跨省运输向运往地省级人民政府公安机关申请。"
     scopeNote := "只列受理申请机关类别，不判断具体机关名称、辖区或机构改革后的职权承继。" },
   [.destinationPrefecture, .destinationProvince]⟩

@[legal_model] def transportAuthorityMapping : LegalModel.EnumerationMapping transportAuthorities where
  entries := [("设区的市级人民政府公安机关", [.destinationPrefecture]),
              ("省级人民政府公安机关", [.destinationProvince])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def requiredTransportAuthority : TransportRoute → TransportAuthority
  | .withinProvince => .destinationPrefecture
  | .crossProvince => .destinationProvince

@[legal_model] def transportAuthorityRule :
    LegalModel (TransportRoute → TransportAuthority) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "受理机关随省内、跨省两类运输分别落于运往地设区的市级或省级人民政府公安机关。"
     scopeNote := "不判断具体运输许可申请是否已被受理或批准。" }, requiredTransportAuthority⟩

@[legal_model] structure TransportFacts where
  transportsFirearms : FactStatus
  holdsPermit : FactStatus
  declaredVariety : FactStatus
  declaredQuantity : FactStatus
  declaredRoute : FactStatus
  declaredMethod : FactStatus
  route : TransportRoute
  requestedToCarry : FactStatus
  carrierHasPermit : FactStatus
  compliesWithPermit : FactStatus

@[legal_model] structure TransportAssessment where
  unlawfulWithoutPermit : FactStatus
  declarationComplete : FactStatus
  requiredAuthority : TransportAuthority
  mustRefuseCarriage : FactStatus
  mustReport : FactStatus
  mustDetain : FactStatus

@[legal_model] def assessTransport (f : TransportFacts) : TransportAssessment :=
  let noPermit := f.holdsPermit.not
  let noCarrierPermit := f.carrierHasPermit.not
  { unlawfulWithoutPermit := f.transportsFirearms.and noPermit
    declarationComplete := f.transportsFirearms.and
      (FactStatus.all [f.declaredVariety, f.declaredQuantity, f.declaredRoute, f.declaredMethod])
    requiredAuthority := transportAuthorityRule.expected f.route
    mustRefuseCarriage := f.requestedToCarry.and noCarrierPermit
    mustReport := f.requestedToCarry.and noCarrierPermit
    mustDetain := f.transportsFirearms.and (noPermit.or f.compliesWithPermit.not) }

@[legal_model] def transportRule : LegalModel (TransportFacts → TransportAssessment) :=
  ⟨{ source := art30p1, methods := [.literal, .systematic]
     supporting := [⟨art30p2, .relatedProvision, "第二款规定无运输许可证时的承运禁止与立即报告义务。"⟩,
                    ⟨art30p3, .relatedProvision, "第三款规定无证或者不按证运输时的扣留。"⟩]
     conclusion := "未经许可不得运输枪支；申请须如实申报品种、数量、路线、方式并领取运输许可证件，省内与跨省分别向运往地设区的市级或省级公安机关申请；无证承运人不得承运并立即报告；公安机关对无证或不按证运输应扣留枪支。"
     scopeNote := "只核对许可申请、路线对应机关、承运与扣留的触发，不判断许可是否实际签发、赔偿责任或刑事责任。"
     assumptions := ["route 以两类枚举表示第30条第1款的省内与跨省运输。"]
     externalFacts := ["实际运输枪支、是否持有许可证件、是否如实申报四项内容、承运请求、承运人是否见许可证、是否按证运输及运输路线。"] },
   assessTransport⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem transport_authority_iff (r : TransportRoute) :
    (transportAuthorityRule.expected r = .destinationPrefecture ↔ r = .withinProvince) ∧
    (transportAuthorityRule.expected r = .destinationProvince ↔ r = .crossProvince) := by
  cases r <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem transport_unpermitted_iff (f : TransportFacts) :
    (transportRule.expected f).unlawfulWithoutPermit = .established ↔
      f.transportsFirearms = .established ∧ f.holdsPermit = .negated := by
  have hNot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  simp [transportRule, assessTransport, FactStatus.and_eq_established_iff, hNot]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem transport_declaration_iff (f : TransportFacts) :
    (transportRule.expected f).declarationComplete = .established ↔
      f.transportsFirearms = .established ∧ f.declaredVariety = .established ∧
      f.declaredQuantity = .established ∧ f.declaredRoute = .established ∧
      f.declaredMethod = .established := by
  simp [transportRule, assessTransport, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem transport_carrier_iff (f : TransportFacts) :
    ((transportRule.expected f).mustRefuseCarriage = .established ∧
      (transportRule.expected f).mustReport = .established) ↔
      f.requestedToCarry = .established ∧ f.carrierHasPermit = .negated := by
  have hNot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  simp [transportRule, assessTransport, FactStatus.and_eq_established_iff, hNot]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem transport_detention_iff (f : TransportFacts) :
    (transportRule.expected f).mustDetain = .established ↔
      f.transportsFirearms = .established ∧
        (f.holdsPermit = .negated ∨ f.compliesWithPermit = .negated) := by
  have hNot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [transportRule, assessTransport, FactStatus.and_eq_established_iff, hNot, hOr]

example :
    transportAuthorityRule.expected .withinProvince = .destinationPrefecture ∧
    transportAuthorityRule.expected .crossProvince = .destinationProvince ∧
    let f : TransportFacts := ⟨.established, .negated, .established, .established,
      .established, .established, .crossProvince, .established, .negated, .established⟩
    (transportRule.expected f).unlawfulWithoutPermit = .established ∧
    (transportRule.expected f).declarationComplete = .established ∧
    (transportRule.expected f).mustDetain = .established ∧
    (transportRule.expected { f with holdsPermit := .undetermined, compliesWithPermit := .established }).mustDetain = .undetermined := by
  simp [transportAuthorityRule, requiredTransportAuthority, transportRule, assessTransport,
    FactStatus.all, FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 第31条：安全可靠封闭式运输设备、专人押运、住宿报告与分开运输 -/

@[legal_source] def art31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 31, "1"⟩
  quotation := "运输枪支必须依照规定使用安全可靠的封闭式运输设备，由专人押运；途中停留住宿的，必须报告当地公安机关。"

@[legal_source] def art31p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 31, "2"⟩
  quotation := "运输枪支、弹药必须依照规定分开运输。"

@[legal_model] structure SafeTransportFacts where
  transportsFirearms : FactStatus
  transportsAmmunition : FactStatus
  usesRequiredClosedEquipment : FactStatus
  hasDedicatedEscort : FactStatus
  stopsForLodging : FactStatus
  reportedToLocalPublicSecurity : FactStatus
  separatesFirearmsAmmunition : FactStatus

@[legal_model] structure SafeTransportAssessment where
  closedEquipmentViolation : FactStatus
  dedicatedEscortViolation : FactStatus
  lodgingReportViolation : FactStatus
  separationViolation : FactStatus

@[legal_model] def assessSafeTransport (f : SafeTransportFacts) : SafeTransportAssessment :=
  { closedEquipmentViolation := f.transportsFirearms.and f.usesRequiredClosedEquipment.not
    dedicatedEscortViolation := f.transportsFirearms.and f.hasDedicatedEscort.not
    lodgingReportViolation :=
      (f.transportsFirearms.and f.stopsForLodging).and f.reportedToLocalPublicSecurity.not
    separationViolation :=
      (f.transportsFirearms.and f.transportsAmmunition).and f.separatesFirearmsAmmunition.not }

@[legal_model] def safeTransportRule : LegalModel (SafeTransportFacts → SafeTransportAssessment) :=
  ⟨{ source := art31p1, methods := [.literal, .systematic]
     supporting := [⟨art31p2, .relatedProvision, "第二款规定枪支、弹药分开运输。"⟩]
     conclusion := "运输枪支须使用安全可靠的封闭式运输设备并由专人押运；途中停留住宿须报告当地公安机关；运输枪支、弹药须按规定分开运输。"
     scopeNote := "只核对各项安全运输义务的违反触发，不判断情节严重、刑事责任或者设备标准的具体技术规范。"
     externalFacts := ["是否运输枪支或弹药、是否使用规定封闭式设备、是否有专人押运、是否途中停留住宿并报告、是否分开运输。"] },
   assessSafeTransport⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem safeTransport_iff (f : SafeTransportFacts) :
    ((safeTransportRule.expected f).closedEquipmentViolation = .established ↔
      f.transportsFirearms = .established ∧ f.usesRequiredClosedEquipment = .negated) ∧
    ((safeTransportRule.expected f).dedicatedEscortViolation = .established ↔
      f.transportsFirearms = .established ∧ f.hasDedicatedEscort = .negated) ∧
    ((safeTransportRule.expected f).lodgingReportViolation = .established ↔
      f.transportsFirearms = .established ∧ f.stopsForLodging = .established ∧
      f.reportedToLocalPublicSecurity = .negated) ∧
    ((safeTransportRule.expected f).separationViolation = .established ↔
      f.transportsFirearms = .established ∧ f.transportsAmmunition = .established ∧
      f.separatesFirearmsAmmunition = .negated) := by
  have hNot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  simp [safeTransportRule, assessSafeTransport, FactStatus.and_eq_established_iff, hNot, and_assoc]

example :
    let f : SafeTransportFacts := ⟨.established, .established, .established,
      .established, .established, .established, .negated⟩
    (safeTransportRule.expected f).separationViolation = .established ∧
    (safeTransportRule.expected { f with separatesFirearmsAmmunition := .established }).separationViolation = .negated ∧
    (safeTransportRule.expected { f with hasDedicatedEscort := .undetermined }).dedicatedEscortViolation = .undetermined := by
  simp [safeTransportRule, assessSafeTransport, FactStatus.and, FactStatus.not]

/-! ## 第32条：禁止邮寄枪支或夹带 -/

@[legal_source] def art32Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 32, "1"⟩
  quotation := "严禁邮寄枪支，或者在邮寄的物品中夹带枪支。"

@[legal_model] def mailBanRule (mailsFirearm concealsFirearmInMail : FactStatus) : FactStatus :=
  mailsFirearm.or concealsFirearmInMail

@[legal_model] def mailBanModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32Text, methods := [.literal]
     conclusion := "邮寄枪支与在邮寄物品中夹带枪支均被禁止，任一成立即触及禁令。"
     scopeNote := "只核对邮寄及夹带禁令的触发，不判断邮寄服务经营者责任或刑事责任。" },
   mailBanRule⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem mailBan_iff (mailsFirearm concealsFirearmInMail : FactStatus) :
    mailBanModel.expected mailsFirearm concealsFirearmInMail = .established ↔
      mailsFirearm = .established ∨ concealsFirearmInMail = .established := by
  cases mailsFirearm <;> cases concealsFirearmInMail <;> decide

/-! ## 第33条：出入境许可原则 -/

@[legal_source] def art33Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 33, "1"⟩
  quotation := "国家严格管理枪支的入境和出境。任何单位或者个人未经许可，不得私自携带枪支入境、出境。"

@[legal_model] structure BorderCarryFacts where
  carriesFirearm : FactStatus
  carriesInbound : FactStatus
  carriesOutbound : FactStatus
  hasPermission : FactStatus

@[legal_model] def unpermittedBorderCarry (f : BorderCarryFacts) : FactStatus :=
  f.carriesFirearm.and ((f.carriesInbound.or f.carriesOutbound).and f.hasPermission.not)

@[legal_model] def borderCarryRule : LegalModel (BorderCarryFacts → FactStatus) :=
  ⟨{ source := art33Text, methods := [.literal, .systematic]
     conclusion := "任何单位或者个人未经许可，携带枪支入境或者出境均属本条禁止的私自携带；具体许可机关分别见第34至36条。"
     scopeNote := "只核对未经许可携带出入境的原则禁令，不判断具体批准机关或边防、海关程序。"
     externalFacts := ["是否携带枪支、是否入境或出境、是否取得相应许可。"] },
   unpermittedBorderCarry⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem borderCarry_iff (f : BorderCarryFacts) :
    borderCarryRule.expected f = .established ↔
      f.carriesFirearm = .established ∧
      (f.carriesInbound = .established ∨ f.carriesOutbound = .established) ∧
      f.hasPermission = .negated := by
  have hNot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [borderCarryRule, unpermittedBorderCarry, FactStatus.and_eq_established_iff, hNot, hOr]

/-! ## 第34条：外交、领事人员携枪入境出境与第2款衔接疑问 -/

@[legal_source] def art34p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 34, "1"⟩
  quotation := "外国驻华外交代表机构、领事机构的人员携带枪支入境，必须事先报经中华人民共和国外交部批准；携带枪支出境，应当事先照会中华人民共和国外交部，办理有关手续。"

@[legal_source] def art34p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 34, "2"⟩
  quotation := "依照前款规定携带入境的枪支，不得携带出所在的驻华机构。"

@[legal_model] structure Art34Case where
  missionPersonnel : FactStatus
  admittedUnderParagraph1 : FactStatus
  intendsExport : FactStatus
  mfaExportNotified : FactStatus
  removedFromMission : FactStatus
  removalNeededForExport : FactStatus
  mfaSpecialArrangement : FactStatus
  consignmentOrTransfer : FactStatus
  separateExitPermit : FactStatus

@[legal_model] structure Art34Assessment where
  exportProcedureRequired : FactStatus
  removalBanApplies : FactStatus
  procedureCompliant : FactStatus
  removalCompliant : FactStatus
  literalCompliant : FactStatus
  exportPathCompleted : FactStatus

@[legal_model] def assessArt34 (c : Art34Case) : Art34Assessment :=
  let procedureRequired := c.missionPersonnel.and c.intendsExport
  let procedureOK := procedureRequired.not.or c.mfaExportNotified
  let removalOK := c.admittedUnderParagraph1.not.or c.removedFromMission.not
  { exportProcedureRequired := procedureRequired
    removalBanApplies := c.admittedUnderParagraph1
    procedureCompliant := procedureOK
    removalCompliant := removalOK
    literalCompliant := procedureOK.and removalOK
    exportPathCompleted := FactStatus.all
      [c.missionPersonnel, c.intendsExport, c.removalNeededForExport,
       c.removedFromMission, c.mfaExportNotified] }

@[legal_model] def art34Rule : LegalModel (Art34Case → Art34Assessment) :=
  ⟨{ source := art34p1, methods := [.literal, .systematic]
     supporting := [⟨art34p2, .relatedProvision, "第二款对依前款携带入境的枪支规定不得携带出所在驻华机构。"⟩]
     conclusion := "第1款对驻华外交、领事机构人员携带枪支出境要求事先照会外交部并办理手续；第2款又禁止依前款入境的枪支带出所在驻华机构。将两款字面同时适用于同一支经批准入境的枪支出境场景时，若出境以带出驻华机构为前提，则完成出境与遵守第2款不能同时成立。"
     scopeNote := "只呈现第34条两款字面衔接和同案候选读法，不认定立法缺陷、不判断外交部实际操作或国际法义务。候选解释全部未核验。"
     assumptions := ["同一支枪支、同一驻华机构、同一人员；removalNeededForExport 表示到达出境口岸需先将枪支带出驻华机构。"]
     externalFacts := ["主体是否为外国驻华外交、领事机构人员，枪支是否依前款经外交部批准入境，是否拟携枪出境，是否已照会并办理手续，是否实际带出驻华机构及出境是否必然要求带出。"] },
   assessArt34⟩

/-- 第34条字面两款同时适用的合规条件。防误报；不作为缺陷入库；待法学复核。 -/
theorem art34_literal_iff (c : Art34Case) :
    (art34Rule.expected c).literalCompliant = .established ↔
      ((c.missionPersonnel = .negated ∨ c.intendsExport = .negated) ∨
        c.mfaExportNotified = .established) ∧
      (c.admittedUnderParagraph1 = .negated ∨ c.removedFromMission = .negated) := by
  have hNot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  have hAndNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [art34Rule, assessArt34, FactStatus.and_eq_established_iff, hNot, hOr, hAndNeg]

/-- 第34条第2款禁止将经批准入境的枪支带出驻华机构；一旦带出即违反。防误报；不作为缺陷入库；待法学复核。 -/
theorem art34_literal_conflict (c : Art34Case)
    (hAdmitted : c.admittedUnderParagraph1 = .established)
    (hRemoved : c.removedFromMission = .established) :
    (art34Rule.expected c).removalBanApplies = .established ∧
    (art34Rule.expected c).removalCompliant = .negated ∧
    (art34Rule.expected c).literalCompliant = .negated := by
  have hBan : (art34Rule.expected c).removalBanApplies = .established := by
    simp [art34Rule, assessArt34, hAdmitted]
  have hRem : (art34Rule.expected c).removalCompliant = .negated := by
    have hNotAdm : c.admittedUnderParagraph1.not = .negated := by rw [hAdmitted]; rfl
    have hNotRem : c.removedFromMission.not = .negated := by rw [hRemoved]; rfl
    simp [art34Rule, assessArt34, hNotAdm, hNotRem, FactStatus.or]
  have hLit : (art34Rule.expected c).literalCompliant = .negated := by
    have hDef : (art34Rule.expected c).literalCompliant =
        (art34Rule.expected c).procedureCompliant.and (art34Rule.expected c).removalCompliant := rfl
    rw [hDef, hRem]
    exact and_negated_right _
  exact ⟨hBan, hRem, hLit⟩

/-- 依前款入境的枪支已完成出境路径时，必然已将枪支带出驻华机构，与第2款字面合规不能同时成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem art34_export_vs_literal_ban (c : Art34Case)
    (hAdmitted : c.admittedUnderParagraph1 = .established) :
    (art34Rule.expected c).exportPathCompleted = .established →
      (art34Rule.expected c).literalCompliant = .negated := by
  intro hExport
  have hList : FactStatus.all
      [c.missionPersonnel, c.intendsExport, c.removalNeededForExport,
       c.removedFromMission, c.mfaExportNotified] = .established := by
    simpa [art34Rule, assessArt34] using hExport
  have hAll := (FactStatus.all_eq_established_iff _).mp hList
  have hRemoved : c.removedFromMission = .established :=
    hAll c.removedFromMission (by simp)
  exact (art34_literal_conflict c hAdmitted hRemoved).2.2

/-- 第34条同一场景下，出境完成与两款字面同时合规不能同时为真。防误报；不作为缺陷入库；待法学复核。 -/
theorem art34_no_literal_dual_satisfaction (c : Art34Case)
    (hAdmitted : c.admittedUnderParagraph1 = .established) :
    ¬ ((art34Rule.expected c).exportPathCompleted = .established ∧
       (art34Rule.expected c).literalCompliant = .established) := by
  intro h
  have hNeg := art34_export_vs_literal_ban c hAdmitted h.1
  rw [h.2] at hNeg
  cases hNeg

/-- 候选解释一：严格并读两款，第2款对经批准入境枪支的禁止包括出境所需带出。 -/
@[legal_auxiliary "第34条候选解释（未核验），仅用于同案分歧对照，不是现行规则或有权解释"]
def art34LiteralCandidate : Candidate Art34Case where
  id := "firearms-34-literal-cumulative"
  provisionId := "cn_04_030#art34"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "枪支管理法第34条两款并存的字面读法"
             scopeNote := "仅作形式化候选对照，尚未核验；未被有权解释采纳。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    (art34Rule.expected c).literalCompliant = .established ∧
    (art34Rule.expected c).exportPathCompleted = .established

/-- 候选解释二：第2款仅限制日常携带出驻华机构，经外交部办理出境手续后可携出。 -/
@[legal_auxiliary "第34条候选解释（未核验），仅用于同案分歧对照，不是现行规则或有权解释"]
def art34DailyCarryCandidate : Candidate Art34Case where
  id := "firearms-34-daily-carry-only"
  provisionId := "cn_04_030#art34"
  methods := [.literal, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第34条第2款仅限制日常携出、不排除出境必要移动的读法"
             scopeNote := "仅作形式化候选对照，尚未核验；未被有权解释采纳。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    c.missionPersonnel = .established ∧ c.intendsExport = .established ∧
    c.mfaExportNotified = .established ∧ c.removalNeededForExport = .established ∧
    c.removedFromMission = .established

/-- 候选解释三：外交部可作特别安排或特别许可，使经批准入境的枪支携出办理出境。 -/
@[legal_auxiliary "第34条候选解释（未核验），仅用于同案分歧对照，不是现行规则或有权解释"]
def art34MfaArrangementCandidate : Candidate Art34Case where
  id := "firearms-34-mfa-special-arrangement"
  provisionId := "cn_04_030#art34"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "经外交部特别安排或特别许可后携枪出境的读法"
             scopeNote := "仅作形式化候选对照，尚未核验；未被有权解释采纳。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    c.missionPersonnel = .established ∧ c.intendsExport = .established ∧
    c.mfaExportNotified = .established ∧ c.mfaSpecialArrangement = .established ∧
    c.removalNeededForExport = .established ∧ c.removedFromMission = .established

/-- 候选解释四：可将入境枪支转交或托运，不由原人员“携带出”驻华机构。 -/
@[legal_auxiliary "第34条候选解释（未核验），仅用于同案分歧对照，不是现行规则或有权解释"]
def art34ConsignmentCandidate : Candidate Art34Case where
  id := "firearms-34-consignment-transfer"
  provisionId := "cn_04_030#art34"
  methods := [.literal, .systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "转交或托运不构成人员携带出驻华机构的读法"
             scopeNote := "仅作形式化候选对照，尚未核验；未被有权解释采纳。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    c.missionPersonnel = .established ∧ c.intendsExport = .established ∧
    c.mfaExportNotified = .established ∧ c.consignmentOrTransfer = .established ∧
    c.removedFromMission = .established

/-- 候选解释五：携枪出境前须另行办理出境许可，未办理则不能携出。 -/
@[legal_auxiliary "第34条候选解释（未核验），仅用于同案分歧对照，不是现行规则或有权解释"]
def art34ExitPermitCandidate : Candidate Art34Case where
  id := "firearms-34-separate-exit-permit"
  provisionId := "cn_04_030#art34"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第34条出境须先另行办理出境许可的读法"
             scopeNote := "仅作形式化候选对照，尚未核验；未被有权解释采纳。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    c.missionPersonnel = .established ∧ c.intendsExport = .established ∧
    c.mfaExportNotified = .established ∧ c.separateExitPermit = .established ∧
    c.removalNeededForExport = .established ∧ c.removedFromMission = .established

/-- 第34条同案分歧对照的合成事实夹具。 -/
@[legal_auxiliary "第34条同案分歧对照的合成事实夹具，不是个案事实认定"]
private def art34Witness : Art34Case :=
  { missionPersonnel := .established
    admittedUnderParagraph1 := .established
    intendsExport := .established
    mfaExportNotified := .established
    removedFromMission := .established
    removalNeededForExport := .established
    mfaSpecialArrangement := .established
    consignmentOrTransfer := .established
    separateExitPermit := .established }

/-- 第34条同案比较的限定事实：驻华机构人员经批准入境后为出境将枪支带出驻华机构。 -/
@[legal_auxiliary "第34条同案比较的限定事实域，不是对现实法律适用的认定"]
private def art34Feasible (c : Art34Case) : Prop :=
  c.missionPersonnel = .established ∧ c.admittedUnderParagraph1 = .established ∧
  c.intendsExport = .established ∧ c.removalNeededForExport = .established ∧
  c.removedFromMission = .established ∧ c.mfaExportNotified = .established

/-- 第34条同案比较的压缩合成见证（外交部特别安排为真，转交托运与另行许可为假）。
它同时否定两个替代读法，用于与其他见证区分五个候选，不是个案事实认定。 -/
@[legal_auxiliary "第34条同案分歧对照的压缩合成事实夹具，不是个案事实认定"]
private def art34WitnessMfaOnly : Art34Case :=
  { art34Witness with
    consignmentOrTransfer := .negated
    separateExitPermit := .negated }

/-- 第34条同案比较的压缩合成见证（转交托运为真，特别安排与另行许可为假）。
它同时否定两个替代读法，用于与其他见证区分五个候选，不是个案事实认定。 -/
@[legal_auxiliary "第34条同案分歧对照的压缩合成事实夹具，不是个案事实认定"]
private def art34WitnessConsignmentOnly : Art34Case :=
  { art34Witness with
    mfaSpecialArrangement := .negated
    separateExitPermit := .negated }

/-- 第34条同一合成场景下，五候选读法两两与严格字面读法分歧；严格字面读法不通过。防误报；不作为缺陷入库；待法学复核。 -/
theorem art34_candidates_disagree :
    art34Feasible art34Witness ∧
    DisagreeOn art34Feasible art34LiteralCandidate.holds art34DailyCarryCandidate.holds ∧
    DisagreeOn art34Feasible art34LiteralCandidate.holds art34MfaArrangementCandidate.holds ∧
    DisagreeOn art34Feasible art34LiteralCandidate.holds art34ConsignmentCandidate.holds ∧
    DisagreeOn art34Feasible art34LiteralCandidate.holds art34ExitPermitCandidate.holds ∧
    (art34Rule.expected art34Witness).removalCompliant = .negated ∧
    (art34Rule.expected art34Witness).literalCompliant = .negated := by
  have hLiteralNeg : ¬ art34LiteralCandidate.holds art34Witness := by
    simp [art34LiteralCandidate, art34Rule, assessArt34, art34Witness, FactStatus.not,
      FactStatus.or, FactStatus.and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art34Feasible, art34Witness]
  · refine ⟨art34Witness, by simp [art34Feasible, art34Witness], Or.inr ⟨?_, hLiteralNeg⟩⟩
    simp [art34DailyCarryCandidate, art34Witness]
  · refine ⟨art34Witness, by simp [art34Feasible, art34Witness], Or.inr ⟨?_, hLiteralNeg⟩⟩
    simp [art34MfaArrangementCandidate, art34Witness]
  · refine ⟨art34Witness, by simp [art34Feasible, art34Witness], Or.inr ⟨?_, hLiteralNeg⟩⟩
    simp [art34ConsignmentCandidate, art34Witness]
  · refine ⟨art34Witness, by simp [art34Feasible, art34Witness], Or.inr ⟨?_, hLiteralNeg⟩⟩
    simp [art34ExitPermitCandidate, art34Witness]
  · simp [art34Rule, assessArt34, art34Witness, FactStatus.not, FactStatus.or, FactStatus.and]
  · simp [art34Rule, assessArt34, art34Witness, FactStatus.not, FactStatus.or, FactStatus.and]

/-- 第34条四个替代读法之间的六对分歧。两个混合见证连同原 `art34Witness`
使五个候选在三个事实上的布尔签名分别为：严格字面 `000`、日常携带 `111`、
特别安排 `110`、转交托运 `101`、另行许可 `100`；签名互异，故少于三个
布尔见证不足以区分五候选（`2² < 5`）。三事实仍全部属于同一限定域。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art34_alternative_candidates_disagree :
    art34Feasible art34WitnessMfaOnly ∧
    art34Feasible art34WitnessConsignmentOnly ∧
    DisagreeOn art34Feasible art34DailyCarryCandidate.holds
      art34MfaArrangementCandidate.holds ∧
    DisagreeOn art34Feasible art34DailyCarryCandidate.holds
      art34ConsignmentCandidate.holds ∧
    DisagreeOn art34Feasible art34DailyCarryCandidate.holds
      art34ExitPermitCandidate.holds ∧
    DisagreeOn art34Feasible art34MfaArrangementCandidate.holds
      art34ConsignmentCandidate.holds ∧
    DisagreeOn art34Feasible art34MfaArrangementCandidate.holds
      art34ExitPermitCandidate.holds ∧
    DisagreeOn art34Feasible art34ConsignmentCandidate.holds
      art34ExitPermitCandidate.holds ∧
    ¬ art34LiteralCandidate.holds art34WitnessMfaOnly ∧
    ¬ art34LiteralCandidate.holds art34WitnessConsignmentOnly := by
  have hMfa : art34Feasible art34WitnessMfaOnly := by
    simp [art34Feasible, art34WitnessMfaOnly, art34Witness]
  have hConsignment : art34Feasible art34WitnessConsignmentOnly := by
    simp [art34Feasible, art34WitnessConsignmentOnly, art34Witness]
  have hDailyMfa : art34DailyCarryCandidate.holds art34WitnessMfaOnly := by
    simp [art34DailyCarryCandidate, art34WitnessMfaOnly, art34Witness]
  have hMfaMfa : art34MfaArrangementCandidate.holds art34WitnessMfaOnly := by
    simp [art34MfaArrangementCandidate, art34WitnessMfaOnly, art34Witness]
  have hConsignmentMfa : ¬ art34ConsignmentCandidate.holds art34WitnessMfaOnly := by
    simp [art34ConsignmentCandidate, art34WitnessMfaOnly, art34Witness]
  have hExitMfa : ¬ art34ExitPermitCandidate.holds art34WitnessMfaOnly := by
    simp [art34ExitPermitCandidate, art34WitnessMfaOnly, art34Witness]
  have hDailyConsignment : art34DailyCarryCandidate.holds art34WitnessConsignmentOnly := by
    simp [art34DailyCarryCandidate, art34WitnessConsignmentOnly, art34Witness]
  have hMfaConsignment : ¬ art34MfaArrangementCandidate.holds art34WitnessConsignmentOnly := by
    simp [art34MfaArrangementCandidate, art34WitnessConsignmentOnly, art34Witness]
  have hConsignmentConsignment :
      art34ConsignmentCandidate.holds art34WitnessConsignmentOnly := by
    simp [art34ConsignmentCandidate, art34WitnessConsignmentOnly, art34Witness]
  have hExitConsignment : ¬ art34ExitPermitCandidate.holds art34WitnessConsignmentOnly := by
    simp [art34ExitPermitCandidate, art34WitnessConsignmentOnly, art34Witness]
  refine ⟨hMfa, hConsignment, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨art34WitnessConsignmentOnly, hConsignment,
      Or.inl ⟨hDailyConsignment, hMfaConsignment⟩⟩
  · exact ⟨art34WitnessMfaOnly, hMfa, Or.inl ⟨hDailyMfa, hConsignmentMfa⟩⟩
  · exact ⟨art34WitnessMfaOnly, hMfa, Or.inl ⟨hDailyMfa, hExitMfa⟩⟩
  · exact ⟨art34WitnessMfaOnly, hMfa, Or.inl ⟨hMfaMfa, hConsignmentMfa⟩⟩
  · exact ⟨art34WitnessMfaOnly, hMfa, Or.inl ⟨hMfaMfa, hExitMfa⟩⟩
  · exact ⟨art34WitnessConsignmentOnly, hConsignment,
      Or.inl ⟨hConsignmentConsignment, hExitConsignment⟩⟩
  · simp [art34LiteralCandidate, art34Rule, assessArt34, art34WitnessMfaOnly, art34Witness,
      FactStatus.not, FactStatus.or, FactStatus.and]
  · simp [art34LiteralCandidate, art34Rule, assessArt34, art34WitnessConsignmentOnly,
      art34Witness, FactStatus.not, FactStatus.or, FactStatus.and]

/-- 第34条五候选解释全部未核验且均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem art34_candidates_unverified :
    art34LiteralCandidate.status = .unverified ∧
    art34DailyCarryCandidate.status = .unverified ∧
    art34MfaArrangementCandidate.status = .unverified ∧
    art34ConsignmentCandidate.status = .unverified ∧
    art34ExitPermitCandidate.status = .unverified ∧
    art34LiteralCandidate.isCurrent = false ∧
    art34DailyCarryCandidate.isCurrent = false ∧
    art34MfaArrangementCandidate.isCurrent = false ∧
    art34ConsignmentCandidate.isCurrent = false ∧
    art34ExitPermitCandidate.isCurrent = false ∧
    (art34Rule.expected art34Witness).literalCompliant = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | decide | simp [art34Rule, assessArt34, art34Witness, FactStatus.not,
      FactStatus.or, FactStatus.and]

/-! ## 第35条：体育代表团射击运动枪支入境出境审批 -/

@[legal_source] def art35Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 35, "1"⟩
  quotation := "外国体育代表团入境参加射击竞技体育活动，或者中国体育代表团出境参加射击竞技体育活动，需要携带射击运动枪支入境、出境的，必须经国务院体育行政主管部门批准。"

@[legal_model] structure SportsDelegationFacts where
  foreignInboundSportActivity : FactStatus
  chineseOutboundSportActivity : FactStatus
  needsSportingFirearm : FactStatus
  approvedByStateCouncilSports : FactStatus

@[legal_model] structure SportsDelegationAssessment where
  approvalRequired : FactStatus
  unapproved : FactStatus

@[legal_model] def assessSportsDelegation (f : SportsDelegationFacts) :
    SportsDelegationAssessment :=
  let route := f.foreignInboundSportActivity.or f.chineseOutboundSportActivity
  let required := route.and f.needsSportingFirearm
  { approvalRequired := required
    unapproved := required.and f.approvedByStateCouncilSports.not }

@[legal_model] def sportsDelegationRule :
    LegalModel (SportsDelegationFacts → SportsDelegationAssessment) :=
  ⟨{ source := art35Text, methods := [.literal]
     conclusion := "外国体育代表团入境或者中国体育代表团出境参加射击竞技体育活动，需要携带射击运动枪支的，必须经国务院体育行政主管部门批准。"
     scopeNote := "只核对两类代表团、体育活动和射击运动枪支的审批触发，不判断体育活动性质或代表团成员范围。"
     externalFacts := ["代表团类别、入境或出境参加射击竞技体育活动、需要携带射击运动枪支、是否经国务院体育行政主管部门批准。"] },
   assessSportsDelegation⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem sportsDelegation_required_iff (f : SportsDelegationFacts) :
    (sportsDelegationRule.expected f).approvalRequired = .established ↔
      (f.foreignInboundSportActivity = .established ∨
        f.chineseOutboundSportActivity = .established) ∧
      f.needsSportingFirearm = .established := by
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [sportsDelegationRule, assessSportsDelegation,
    FactStatus.and_eq_established_iff, hOr]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem sportsDelegation_unapproved_iff (f : SportsDelegationFacts) :
    (sportsDelegationRule.expected f).unapproved = .established ↔
      ((f.foreignInboundSportActivity = .established ∨
        f.chineseOutboundSportActivity = .established) ∧
        f.needsSportingFirearm = .established) ∧
      f.approvedByStateCouncilSports = .negated := by
  have hNot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [sportsDelegationRule, assessSportsDelegation,
    FactStatus.and_eq_established_iff, hNot, hOr, and_assoc]

/-! ## 第36条：第34、35条以外其他人员的审批 -/

@[legal_source] def art36Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 36, "1"⟩
  quotation := "本法第三十四条、第三十五条规定以外的其他人员携带枪支入境、出境，应当事先经国务院公安部门批准。"

@[legal_model] structure OtherPersonnelFacts where
  outsideArticles34And35 : FactStatus
  carriesInbound : FactStatus
  carriesOutbound : FactStatus
  approvedByStateCouncilPublicSecurity : FactStatus

@[legal_model] structure OtherPersonnelAssessment where
  approvalRequired : FactStatus
  unapproved : FactStatus

@[legal_model] def assessOtherPersonnel (f : OtherPersonnelFacts) :
    OtherPersonnelAssessment :=
  let required := f.outsideArticles34And35.and (f.carriesInbound.or f.carriesOutbound)
  { approvalRequired := required
    unapproved := required.and f.approvedByStateCouncilPublicSecurity.not }

@[legal_model] def otherPersonnelRule :
    LegalModel (OtherPersonnelFacts → OtherPersonnelAssessment) :=
  ⟨{ source := art36Text, methods := [.literal, .systematic]
     conclusion := "不属于第34、35条所列人员的人员携带枪支入境或出境，应当事先经国务院公安部门批准。"
     scopeNote := "只核对其他人员审批触发，不判断个案是否属于第34或35条人员或是否已获批准。"
     externalFacts := ["人员是否属于第34、35条以外、是否携带枪支入境或出境、是否事先经国务院公安部门批准。"] },
   assessOtherPersonnel⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem otherPersonnel_required_iff (f : OtherPersonnelFacts) :
    (otherPersonnelRule.expected f).approvalRequired = .established ↔
      f.outsideArticles34And35 = .established ∧
      (f.carriesInbound = .established ∨ f.carriesOutbound = .established) := by
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [otherPersonnelRule, assessOtherPersonnel,
    FactStatus.and_eq_established_iff, hOr]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem otherPersonnel_unapproved_iff (f : OtherPersonnelFacts) :
    (otherPersonnelRule.expected f).unapproved = .established ↔
      (f.outsideArticles34And35 = .established ∧
        (f.carriesInbound = .established ∨ f.carriesOutbound = .established)) ∧
      f.approvedByStateCouncilPublicSecurity = .negated := by
  have hNot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [otherPersonnelRule, assessOtherPersonnel,
    FactStatus.and_eq_established_iff, hNot, hOr, and_assoc]

/-! ## 第37条：入境登记、携运许可、海关放行与出境手续 -/

@[legal_source] def art37p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 37, "1"⟩
  quotation := "经批准携带枪支入境的，入境时，应当凭批准文件在入境地边防检查站办理枪支登记，申请领取枪支携运许可证件，向海关申报，海关凭枪支携运许可证件放行；到达目的地后，凭枪支携运许可证件向设区的市级人民政府公安机关申请换发持枪证件。"

@[legal_source] def art37p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 37, "2"⟩
  quotation := "经批准携带枪支出境的，出境时，应当凭批准文件向出境地海关申报，边防检查站凭批准文件放行。"

@[legal_model] structure InboundProcedureFacts where
  approvedInbound : FactStatus
  atInboundBorder : FactStatus
  destinationReached : FactStatus
  carryPermitPresentedToCustoms : FactStatus

@[legal_model] structure InboundProcedureAssessment where
  borderRegistrationRequired : FactStatus
  carryPermitApplicationRequired : FactStatus
  customsDeclarationRequired : FactStatus
  destinationExchangeRequired : FactStatus
  customsReleaseBasis : FactStatus

@[legal_model] def assessInboundProcedure (f : InboundProcedureFacts) :
    InboundProcedureAssessment :=
  let trigger := f.approvedInbound.and f.atInboundBorder
  { borderRegistrationRequired := trigger
    carryPermitApplicationRequired := trigger
    customsDeclarationRequired := trigger
    destinationExchangeRequired := trigger.and f.destinationReached
    customsReleaseBasis := trigger.and f.carryPermitPresentedToCustoms }

@[legal_model] def inboundProcedureRule :
    LegalModel (InboundProcedureFacts → InboundProcedureAssessment) :=
  ⟨{ source := art37p1, methods := [.literal]
     conclusion := "经批准携带枪支入境的，入境时凭批准文件在入境地边防检查站办理登记、申请领取携运许可证件并向海关申报，海关凭携运许可证件放行；到达目的地后凭携运许可证件向设区的市级人民政府公安机关申请换发持枪证件。"
     scopeNote := "只核对本条规定的程序触发与凭证依据，不判断批准文件形式、口岸机关具体分工或许可证期限。"
     externalFacts := ["经批准携带枪支入境、到达入境地边防检查站、到达目的地、向海关出示携运许可证件。"] },
   assessInboundProcedure⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inboundEntryDuties_iff (f : InboundProcedureFacts) :
    ((inboundProcedureRule.expected f).borderRegistrationRequired = .established ↔
      f.approvedInbound = .established ∧ f.atInboundBorder = .established) ∧
    ((inboundProcedureRule.expected f).carryPermitApplicationRequired = .established ↔
      f.approvedInbound = .established ∧ f.atInboundBorder = .established) ∧
    ((inboundProcedureRule.expected f).customsDeclarationRequired = .established ↔
      f.approvedInbound = .established ∧ f.atInboundBorder = .established) := by
  simp [inboundProcedureRule, assessInboundProcedure, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inboundDestinationAndRelease_iff (f : InboundProcedureFacts) :
    ((inboundProcedureRule.expected f).destinationExchangeRequired = .established ↔
      f.approvedInbound = .established ∧ f.atInboundBorder = .established ∧
      f.destinationReached = .established) ∧
    ((inboundProcedureRule.expected f).customsReleaseBasis = .established ↔
      f.approvedInbound = .established ∧ f.atInboundBorder = .established ∧
      f.carryPermitPresentedToCustoms = .established) := by
  simp [inboundProcedureRule, assessInboundProcedure, FactStatus.and_eq_established_iff, and_assoc]

@[legal_model] structure OutboundProcedureFacts where
  approvedOutbound : FactStatus
  atOutboundBorder : FactStatus
  approvalDocumentPresented : FactStatus

@[legal_model] structure OutboundProcedureAssessment where
  customsDeclarationRequired : FactStatus
  borderReleaseBasis : FactStatus

@[legal_model] def assessOutboundProcedure (f : OutboundProcedureFacts) :
    OutboundProcedureAssessment :=
  let trigger := f.approvedOutbound.and f.atOutboundBorder
  { customsDeclarationRequired := trigger
    borderReleaseBasis := trigger.and f.approvalDocumentPresented }

@[legal_model] def outboundProcedureRule :
    LegalModel (OutboundProcedureFacts → OutboundProcedureAssessment) :=
  ⟨{ source := art37p2, methods := [.literal]
     conclusion := "经批准携带枪支出境的，出境时凭批准文件向出境地海关申报，边防检查站凭批准文件放行。"
     scopeNote := "只核对出境申报与边检放行依据的触发，不判断批准文件真实性或海关、边检具体权限。"
     externalFacts := ["经批准携带枪支出境、到达出境口岸、出示批准文件。"] },
   assessOutboundProcedure⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem outboundProcedure_iff (f : OutboundProcedureFacts) :
    ((outboundProcedureRule.expected f).customsDeclarationRequired = .established ↔
      f.approvedOutbound = .established ∧ f.atOutboundBorder = .established) ∧
    ((outboundProcedureRule.expected f).borderReleaseBasis = .established ↔
      f.approvedOutbound = .established ∧ f.atOutboundBorder = .established ∧
      f.approvalDocumentPresented = .established) := by
  simp [outboundProcedureRule, assessOutboundProcedure,
    FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第38条：外国交通运输工具携带枪支入境或过境 -/

@[legal_source] def art38Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", 38, "1"⟩
  quotation := "外国交通运输工具携带枪支入境或者过境的，交通运输工具负责人必须向边防检查站申报，由边防检查站加封，交通运输工具出境时予以启封。"

@[legal_model] structure ForeignVehicleFacts where
  foreignTransportVehicle : FactStatus
  carriesFirearms : FactStatus
  inbound : FactStatus
  inTransit : FactStatus
  atExit : FactStatus

@[legal_model] structure ForeignVehicleAssessment where
  declarationRequired : FactStatus
  sealingRequired : FactStatus
  unsealingOnExitRequired : FactStatus

@[legal_model] def assessForeignVehicle (f : ForeignVehicleFacts) :
    ForeignVehicleAssessment :=
  let trigger := FactStatus.all
    [f.foreignTransportVehicle, f.carriesFirearms, f.inbound.or f.inTransit]
  { declarationRequired := trigger
    sealingRequired := trigger
    unsealingOnExitRequired := trigger.and f.atExit }

@[legal_model] def foreignVehicleRule :
    LegalModel (ForeignVehicleFacts → ForeignVehicleAssessment) :=
  ⟨{ source := art38Text, methods := [.literal]
     conclusion := "外国交通运输工具携带枪支入境或者过境的，负责人必须向边防检查站申报，由边防检查站加封，交通运输工具出境时予以启封。"
     scopeNote := "只核对申报、加封与出境启封的触发，不判断交通运输工具种类、负责人身份或过境停留安排。"
     externalFacts := ["是否外国交通运输工具、是否携带枪支、是否入境或者过境、是否到达出境环节。"] },
   assessForeignVehicle⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem foreignVehicle_iff (f : ForeignVehicleFacts) :
    ((foreignVehicleRule.expected f).declarationRequired = .established ↔
      f.foreignTransportVehicle = .established ∧ f.carriesFirearms = .established ∧
      (f.inbound = .established ∨ f.inTransit = .established)) ∧
    ((foreignVehicleRule.expected f).sealingRequired = .established ↔
      f.foreignTransportVehicle = .established ∧ f.carriesFirearms = .established ∧
      (f.inbound = .established ∨ f.inTransit = .established)) ∧
    ((foreignVehicleRule.expected f).unsealingOnExitRequired = .established ↔
      f.foreignTransportVehicle = .established ∧ f.carriesFirearms = .established ∧
      (f.inbound = .established ∨ f.inTransit = .established) ∧
      f.atExit = .established) := by
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [foreignVehicleRule, assessForeignVehicle, FactStatus.all_eq_established_iff,
    FactStatus.and_eq_established_iff, hOr, and_assoc]

example :
    let f : ForeignVehicleFacts := ⟨.established, .established, .negated, .established, .established⟩
    (foreignVehicleRule.expected f).declarationRequired = .established ∧
    (foreignVehicleRule.expected f).sealingRequired = .established ∧
    (foreignVehicleRule.expected f).unsealingOnExitRequired = .established ∧
    (foreignVehicleRule.expected { f with atExit := .negated }).unsealingOnExitRequired = .negated := by
  simp [foreignVehicleRule, assessForeignVehicle, FactStatus.all, FactStatus.and, FactStatus.or]

example :
    let f : ForeignVehicleFacts := ⟨.established, .established, .undetermined, .negated, .established⟩
    (foreignVehicleRule.expected f).declarationRequired = .undetermined ∧
    (foreignVehicleRule.expected f).sealingRequired = .undetermined ∧
    (foreignVehicleRule.expected { f with inbound := .established }).declarationRequired = .established := by
  simp [foreignVehicleRule, assessForeignVehicle, FactStatus.all, FactStatus.and, FactStatus.or]

end CnLaw.Semantics.FirearmsControl

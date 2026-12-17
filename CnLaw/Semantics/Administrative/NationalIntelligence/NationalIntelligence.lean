import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：《中华人民共和国国家情报法》（2017 年制定，2018-04-27 修正）

本模块面向全国性法律目录中尚未覆盖的《中华人民共和国国家情报法》（`cn_04_065`，
2017 年 6 月 27 日第十二届全国人民代表大会常务委员会第二十八次会议通过，2017 年 6 月 28 日起施行；
根据 2018 年 4 月 27 日第十三届全国人民代表大会常务委员会第二次会议
《关于修改〈中华人民共和国国境卫生检疫法〉等六部法律的决定》修正并自公布之日起施行；
官方来源：中国人大网 `http://www.npc.gov.cn/npc/c2/c30834/201905/t20190521_281475.html`），
对其施行与修正时间轴（第 32 条与 2018 修正决定）、三类国家情报工作机构定义（第 5 条）、
技术侦察与身份保护严格审批（第 15 条）、进入限制区域/询问/调取双程序门控（第 16 条）、
紧急通行便利与优先使用/征用四类客体及相关义务（第 17 条）、提请免检便利（第 18 条）、
内部保密与禁止红线（第 19 条）、人身安全保护营救范围（第 23 条）、2018 年修正版八大协助安置部门（第 24 条）、
伤残牺牲抚恤与协助财产损失补偿（第 25 条）以及四条法律责任分流与主体权限不对称（第 28–31 条）
进行纯 Lean 4 形式化建模与性质证明。

## 计量口径与建模约束
- **日期与期限**：用 `Ymd.ofDay?` 校验公历 `YYYYMMDD` 输入，非法日期在两项判断中均返回 `false`；
  第 28、29 条“十五日以下拘留”以整日（`Nat`）表达，合法拘留区间为闭区间 `[1, 15]` 日（含 15 日，不含 0 日）。
- **三值认识状态**：批准手续、出示证件、紧急任务、工作需要、人身威胁、造成损失及是否构成犯罪等外部事实
  均采用 `CnLaw.Organization.FactStatus` 与 `Option` 承载，缺证保持 `.undetermined`，不静默推定成立或否定。
- **跨条不对称与待复核线索（反隐藏冲突）**：
  1. 第 5 条明列三类国家情报工作机构（国家安全机关、公安机关情报机构、军队情报机构），
     但第 28、29 条行政警告/拘留处罚权仅授予国家安全机关、公安机关，不包含军队情报机构；
  2. 第 19、31 条对内部主体禁止泄露“国家秘密、商业秘密和个人信息”三类客体，而第 29 条行政拘留/警告罚则
     仅覆盖“与国家情报工作有关的国家秘密”，与第 7 条第 1 款“保守所知悉的国家情报工作秘密”亦存在口径差异；
  3. 第 23 条人身安全保护、营救明列主体为工作人员及“与国家情报工作机构建立合作关系的人员”及其近亲属，
     未直接涵盖仅依第 7、14 条履行一般协助义务而未建立第 12 条合作关系的普通公民。

## 建模边界（未建模事项）
- “国家有关规定”“严格的批准手续”“必要措施”“妥善安置”“相应费用”“相应抚恤优待”等配套规范或裁量标准
  由外部行政法规、部门规章及个案事实决定；
- 第 18 条“等机关”与第 24 条第 2 款“等有关部门”开放兜底不自动扩张法定明列范围；
- 第 30 条转致《治安管理处罚法》的具体处罚档次及第 28–31 条构成犯罪时的《刑法》罪名与量刑另属对应法律专题。
-/

namespace CnLaw.Semantics.NationalIntelligence
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 一、施行日期与 2018 修正版别边界（第 32 条） -/

/-- 原法法定施行日期：2017 年 6 月 28 日（`YYYYMMDD`）。 -/
@[legal_model] def originalEffectiveDate : Nat := 20170628

/-- 2018 年修正决定公布并施行日期：2018 年 4 月 27 日（`YYYYMMDD`）。 -/
@[legal_model] def amendment2018Date : Nat := 20180427

/-- 按公历 `YYYYMMDD` 判断《国家情报法》当日是否已施行。 -/
@[legal_model] def inForceOn (ymd : Nat) : Bool :=
  (Ymd.ofDay? ymd).isSome && decide (originalEffectiveDate ≤ ymd)

/-- 按公历 `YYYYMMDD` 判断当日是否适用 2018-04-27 修正版（含第 24 条第 2 款部门名单修正）。 -/
@[legal_model] def in2018EditionOn (ymd : Nat) : Bool :=
  (Ymd.ofDay? ymd).isSome && decide (amendment2018Date ≤ ymd)

@[legal_source] def sourceArt32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 32, "1"⟩
  quotation := "本法自2017年6月28日起施行。"

@[legal_source] def sourceAmendment2018 : LawSource.SourceText where
  provision := ⟨.pending "npc_20180427_six_laws_amendment" "全国人民代表大会常务委员会关于修改《中华人民共和国国境卫生检疫法》等六部法律的决定", "2018-04-27", 6, "1"⟩
  quotation := "将第二十四条第二款中的“人力资源和社会保障”修改为“人力资源社会保障、退役军人事务、医疗保障”。本决定自公布之日起施行。"

@[legal_model] def effectiveTimelineBinding :
    LegalModel (Nat × Nat × (Nat → Bool) × (Nat → Bool)) :=
  ⟨{ source := sourceArt32p1
     methods := [.literal, .historical]
     conclusion := "《国家情报法》自 2017 年 6 月 28 日起施行；2018 年 4 月 27 日修正决定自公布之日起施行，故 20170628 至 20180426 适用原版，20180427 起适用 2018 修正版。"
     scopeNote := "仅刻画本法整法施行日与 2018 修正版生效起点，不涉及个案溯及力。"
     supporting := [⟨sourceAmendment2018, .historicalText, "2018 年 4 月 27 日十三届全国人大常委会第二次会议修正决定修改第 24 条第 2 款并自公布之日起施行。"⟩]
     assumptions := ["仅对通过公历校验的 YYYYMMDD 整数比较施行日与修正日。"] },
   (originalEffectiveDate, amendment2018Date, inForceOn, in2018EditionOn)⟩

/-- 第 32 条充要定理：本法于指定日期已施行，当且仅当该日期为合法公历日期且不早于 20170628。 -/
theorem art32_in_force_iff (ymd : Nat) :
    inForceOn ymd = true ↔ (Ymd.ofDay? ymd).isSome = true ∧ 20170628 ≤ ymd := by
  unfold inForceOn originalEffectiveDate
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- 2018 修正版适用充要定理：当日适用 2018 修正版，当且仅当输入为合法公历日期且不早于 20180427。 -/
theorem edition2018_iff (ymd : Nat) :
    in2018EditionOn ymd = true ↔ (Ymd.ofDay? ymd).isSome = true ∧ 20180427 ≤ ymd := by
  unfold in2018EditionOn amendment2018Date
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- 2018 修正版生效必然蕴含本法已施行。 -/
theorem edition2018_implies_in_force (ymd : Nat)
    (h : in2018EditionOn ymd = true) : inForceOn ymd = true := by
  rw [edition2018_iff] at h
  rw [art32_in_force_iff]
  exact ⟨h.1, Nat.le_trans (by decide : 20170628 ≤ 20180427) h.2⟩

/-- 施行与修正日期临界锚点：2017-06-27 未施行、2017-06-28 施行但未进入 2018 版、2018-04-27 进入 2018 版。 -/
example : inForceOn 20170627 = false ∧
    inForceOn 20170628 = true ∧
    in2018EditionOn 20180426 = false ∧
    in2018EditionOn 20180427 = true := by
  decide

-- 非法日、非法月与平年 2 月 29 日均被拒绝，闰日仍可通过。
example : inForceOn 20170632 = false ∧ in2018EditionOn 20189999 = false := by decide
example : inForceOn 20181301 = false ∧ in2018EditionOn 20181301 = false := by decide
example : inForceOn 20190229 = false ∧ in2018EditionOn 20190229 = false := by decide
example : inForceOn 20200229 = true ∧ in2018EditionOn 20200229 = true := by decide

/-! ## 二、三类国家情报工作机构法定定义（第 5 条） -/

/-- 第 5 条第 1 款统称的“国家情报工作机构”三类法定主体。 -/
@[legal_model, legal_non_action] inductive IntelligenceAgency where
  /-- 国家安全机关。 -/
  | stateSecurity
  /-- 公安机关情报机构（注意区分于一般公安机关整体）。 -/
  | publicSecurityIntel
  /-- 军队情报机构。 -/
  | militaryIntel
  deriving DecidableEq, Repr

@[legal_source] def sourceArt5p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 5, "1"⟩
  quotation := "国家安全机关和公安机关情报机构、军队情报机构（以下统称国家情报工作机构）按照职责分工，相互配合，做好情报工作、开展情报行动。"

/-- 第 5 条第 1 款明列的国家情报工作机构完整名单。 -/
@[legal_model] def intelligenceAgencyScope : LegalModel (List IntelligenceAgency) :=
  ⟨{ source := sourceArt5p1
     methods := [.literal]
     conclusion := "本法所称“国家情报工作机构”限定为国家安全机关、公安机关情报机构与军队情报机构三类。"
     scopeNote := "仅界定本法术语“国家情报工作机构”的外延，不替代第 28、29 条行政处罚机关范围。" },
   [.stateSecurity, .publicSecurityIntel, .militaryIntel]⟩

/-- 第 5 条第 1 款三类机构原文词项映射。 -/
@[legal_model] def intelligenceAgencyMapping :
    LegalModel.EnumerationMapping intelligenceAgencyScope :=
  { entries :=
      [("国家安全机关", [.stateSecurity]),
       ("公安机关情报机构", [.publicSecurityIntel]),
       ("军队情报机构", [.militaryIntel])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 5 条全称覆盖定理：任一国家情报工作机构构造子均属于法定三类名单。 -/
theorem art5_agency_mem_scope (a : IntelligenceAgency) :
    a ∈ intelligenceAgencyScope.expected := by
  cases a <;> decide

/-! ## 三、职权行使与差异化程序门控（第 15、16、17、18 条） -/

/-- 第 15 条：国家情报工作机构采取技术侦察措施和身份保护措施的法定前提。
须同时满足：主体为三类国家情报工作机构、具备工作需要、符合国家有关规定、经过严格的批准手续。 -/
@[legal_model] def art15SpecialMeasureAuthorized
    (agency : Option IntelligenceAgency)
    (workNeed followsRegulations strictApproval : FactStatus) : FactStatus :=
  let agencyStatus : FactStatus :=
    match agency with
    | none => .undetermined
    | some _ => .established
  FactStatus.all [agencyStatus, workNeed, followsRegulations, strictApproval]

@[legal_source] def sourceArt15p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 15, "1"⟩
  quotation := "国家情报工作机构根据工作需要，按照国家有关规定，经过严格的批准手续，可以采取技术侦察措施和身份保护措施。"

@[legal_model] def art15Binding :
    LegalModel (Option IntelligenceAgency → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt15p1
     methods := [.literal]
     conclusion := "技术侦察措施与身份保护措施须由国家情报工作机构根据工作需要、按照国家有关规定并经过严格的批准手续采取。"
     scopeNote := "仅检验法定主体与三项程序前提是否齐备，不判定“严格的批准手续”在各系统内的具体审批层级。"
     externalFacts := ["实施主体身份、工作需要、是否符合国家有关规定以及是否履行严格批准手续。"] },
   art15SpecialMeasureAuthorized⟩

/-- 第 15 条充要定理：采取技术侦察或身份保护措施前提成立，当且仅当主体已核定为国家情报工作机构且三项法定前提均成立。 -/
theorem art15_authorized_iff (agency : Option IntelligenceAgency)
    (need reg appr : FactStatus) :
    art15SpecialMeasureAuthorized agency need reg appr = .established ↔
      agency.isSome = true ∧ need = .established ∧ reg = .established ∧ appr = .established := by
  cases agency with
  | none => cases need <;> cases reg <;> cases appr <;> decide
  | some a => cases a <;> cases need <;> cases reg <;> cases appr <;> decide

/-- 第 15 条严格审批硬约束：未经严格批准手续（`.negated`），无论其余条件如何均不得采取技术侦察或身份保护措施。 -/
theorem art15_no_strict_approval_negated (agency : Option IntelligenceAgency)
    (need reg : FactStatus) :
    art15SpecialMeasureAuthorized agency need reg .negated = .negated := by
  cases agency with
  | none => cases need <;> cases reg <;> decide
  | some a => cases a <;> cases need <;> cases reg <;> decide

/-- 第 16 条明列的三类现场调查与调取行动。 -/
@[legal_model, legal_action] inductive Art16Action where
  /-- 进入限制进入的有关区域、场所。 -/
  | enterRestrictedArea
  /-- 向有关机关、组织和个人了解、询问有关情况。 -/
  | inquire
  /-- 查阅或者调取有关的档案、资料、物品。 -/
  | inspectOrRetrieve
  deriving DecidableEq, Repr

/-- 第 16 条：国家情报工作机构工作人员依法执行任务时，行使进入限制区域、询问或查阅调取职权的双程序门控
（须同时经过批准并出示相应证件）。 -/
@[legal_model] def art16ActionAuthorized
    (action : Option Art16Action)
    (onLawfulMission followsRegulations approved credentialsShown : FactStatus) : FactStatus :=
  let actionStatus : FactStatus :=
    match action with
    | none => .undetermined
    | some _ => .established
  FactStatus.all [actionStatus, onLawfulMission, followsRegulations, approved, credentialsShown]

@[legal_source] def sourceArt16p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 16, "1"⟩
  quotation := "国家情报工作机构工作人员依法执行任务时，按照国家有关规定，经过批准，出示相应证件，可以进入限制进入的有关区域、场所，可以向有关机关、组织和个人了解、询问有关情况，可以查阅或者调取有关的档案、资料、物品。"

@[legal_model] def art16ActionScope : LegalModel (List Art16Action) :=
  ⟨{ source := sourceArt16p1
     methods := [.literal]
     conclusion := "第 16 条明列进入限制区域/场所、了解询问情况与查阅调取档案资料物品三类行动。"
     scopeNote := "三类行动共享同一“依法执行任务 + 国家规定 + 经过批准 + 出示相应证件”前置门槛。" },
   [.enterRestrictedArea, .inquire, .inspectOrRetrieve]⟩

@[legal_model] def art16ActionMapping :
    LegalModel.EnumerationMapping art16ActionScope :=
  { entries :=
      [("进入限制进入的有关区域、场所", [.enterRestrictedArea]),
       ("了解、询问有关情况", [.inquire]),
       ("查阅或者调取有关的档案、资料、物品", [.inspectOrRetrieve])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 16 条动作到共享抽象动作词汇的唯一适配器。 -/
@[legal_model] def art16ActionToShared :
    Art16Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action
  | .enterRestrictedArea => [.execute]
  | .inquire => [.hear]
  | .inspectOrRetrieve => [.examine]

@[legal_model] def art16ActionAdapter :
    LegalModel (Art16Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := sourceArt16p1
     methods := [.literal]
     conclusion := "将第 16 条三类调查行动映射至跨专题抽象动作词汇：进入限制区域对应 execute，了解询问对应 hear，查阅调取对应 examine。"
     scopeNote := "仅记录抽象动作映射，不扩大第 16 条法定前置审批与亮证要件。" },
   art16ActionToShared⟩

@[legal_model] def art16Binding :
    LegalModel (Option Art16Action → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt16p1
     methods := [.literal]
     conclusion := "国家情报工作机构工作人员行使第 16 条三类调查职权时，必须依法执行任务、符合国家有关规定、经过批准并出示相应证件。"
     scopeNote := "经过批准与出示相应证件为并列硬要件，缺一不可；未核实任何一项均保持 .undetermined。"
     externalFacts := ["是否系依法执行任务、是否符合国家有关规定、是否经过批准及是否出示相应证件。"] },
   art16ActionAuthorized⟩

/-- 第 16 条充要定理：行使第 16 条任一行动前提成立，当且仅当行动已明确且四项法定要件（含批准与出示证件）均成立。 -/
theorem art16_authorized_iff (act : Option Art16Action)
    (mission reg appr cred : FactStatus) :
    art16ActionAuthorized act mission reg appr cred = .established ↔
      act.isSome = true ∧ mission = .established ∧ reg = .established ∧
      appr = .established ∧ cred = .established := by
  cases act with
  | none => cases mission <;> cases reg <;> cases appr <;> cases cred <;> decide
  | some a => cases a <;> cases mission <;> cases reg <;> cases appr <;> cases cred <;> decide

/-- 第 16 条亮证硬约束：未出示相应证件时，即便已经批准亦不得行使第 16 条职权。 -/
theorem art16_without_credentials_negated (act : Option Art16Action)
    (mission reg appr : FactStatus) :
    art16ActionAuthorized act mission reg appr .negated = .negated := by
  cases act with
  | none => cases mission <;> cases reg <;> cases appr <;> decide
  | some a => cases a <;> cases mission <;> cases reg <;> cases appr <;> decide

/-- 第 17 条第 1 款：工作人员因执行紧急任务需要，经出示相应证件，可以享受通行便利。 -/
@[legal_model] def art17p1PassagePriorityEligible
    (isAgencyStaff urgentMission credentialsShown : FactStatus) : FactStatus :=
  FactStatus.all [isAgencyStaff, urgentMission, credentialsShown]

/-- 第 17 条第 2 款明列可优先使用或者依法征用的四类财产客体。 -/
@[legal_model, legal_non_action] inductive RequisitionObject where
  /-- 交通工具。 -/
  | vehicle
  /-- 通信工具。 -/
  | commTool
  /-- 场地。 -/
  | site
  /-- 建筑物。 -/
  | building
  deriving DecidableEq, Repr

/-- 第 17 条第 2 款：优先使用或依法征用四类客体的法定前提。 -/
@[legal_model] def art17p2RequisitionEligible
    (obj : Option RequisitionObject)
    (isAgencyStaff workNeed followsRegulations : FactStatus) : FactStatus :=
  let objStatus : FactStatus :=
    match obj with
    | none => .undetermined
    | some _ => .established
  FactStatus.all [objStatus, isAgencyStaff, workNeed, followsRegulations]

/-- 第 17 条第 2 款优先使用或征用涉及的三项法定附随义务结构。 -/
@[legal_model] structure Art17PostUseObligations where
  /-- 任务完成后应当及时归还或者恢复原状。 -/
  mustReturnOrRestore : FactStatus
  /-- 任务完成后应当依照规定支付相应费用（不以造成损失为前提）。 -/
  mustPayFee : FactStatus
  /-- 造成损失的，应当补偿（仅判定义务成立，不判断给付时点）。 -/
  mustCompensateLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第 17 条第 2 款任务完成触发归还或恢复原状及支付费用。
分号后的补偿义务单以造成损失为条件，损失未核定时保持未定。 -/
@[legal_model] def art17p2PostUseObligations
    (missionCompleted lossCaused : FactStatus) : Art17PostUseObligations :=
  { mustReturnOrRestore := missionCompleted
    mustPayFee := missionCompleted
    mustCompensateLoss := lossCaused }

@[legal_source] def sourceArt17p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 17, "1"⟩
  quotation := "国家情报工作机构工作人员因执行紧急任务需要，经出示相应证件，可以享受通行便利。"

@[legal_source] def sourceArt17p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 17, "2"⟩
  quotation := "国家情报工作机构工作人员根据工作需要，按照国家有关规定，可以优先使用或者依法征用有关机关、组织和个人的交通工具、通信工具、场地和建筑物，必要时，可以设置相关工作场所和设备、设施，任务完成后应当及时归还或者恢复原状，并依照规定支付相应费用；造成损失的，应当补偿。"

@[legal_model] def art17p1Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt17p1
     methods := [.literal]
     conclusion := "紧急通行便利要求主体为国家情报工作机构工作人员、因执行紧急任务需要且经出示相应证件。"
     scopeNote := "仅判定通行便利的法定触发前提，不涉及具体交通管制或豁免细则。"
     externalFacts := ["工作人员身份、是否属于紧急任务需要以及是否出示相应证件。"] },
   art17p1PassagePriorityEligible⟩

@[legal_model] def requisitionObjectScope : LegalModel (List RequisitionObject) :=
  ⟨{ source := sourceArt17p2
     methods := [.literal]
     conclusion := "第 17 条第 2 款明列可优先使用或依法征用的四类客体：交通工具、通信工具、场地和建筑物。"
     scopeNote := "仅覆盖本款明列四类财产客体，不含“设置相关工作场所和设备、设施”之独立必要时权能。" },
   [.vehicle, .commTool, .site, .building]⟩

@[legal_model] def requisitionObjectMapping :
    LegalModel.EnumerationMapping requisitionObjectScope :=
  { entries :=
      [("交通工具", [.vehicle]),
       ("通信工具", [.commTool]),
       ("场地", [.site]),
       ("建筑物", [.building])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art17p2Binding :
    LegalModel ((Option RequisitionObject → FactStatus → FactStatus → FactStatus → FactStatus) ×
      (FactStatus → FactStatus → Art17PostUseObligations)) :=
  ⟨{ source := sourceArt17p2
     methods := [.literal]
     conclusion := "优先使用或征用明列四类客体须根据工作需要并按国家有关规定；任务完成后须及时归还或恢复原状并支付相应费用，造成损失的另须补偿。"
     scopeNote := "任务完成仅限定归还或恢复原状及支付费用。造成损失即发生补偿义务，不据此推定给付时点。"
     externalFacts := ["任务完成情况、损失及因果关系、费用与补偿标准、实际给付时点。"] },
   (art17p2RequisitionEligible, art17p2PostUseObligations)⟩

/-- 第 17 条第 1 款充要定理：享有通行便利当且仅当系工作人员、执行紧急任务需要且出示相应证件。 -/
theorem art17p1_passage_iff (staff urgent cred : FactStatus) :
    art17p1PassagePriorityEligible staff urgent cred = .established ↔
      staff = .established ∧ urgent = .established ∧ cred = .established := by
  cases staff <;> cases urgent <;> cases cred <;> decide

/-- 第 17 条第 2 款费用与补偿分离定理：任务完成且未造成损失时，仍须及时归还/恢复原状并支付相应费用，但损失补偿义务否定。 -/
theorem art17p2_fee_independent_of_loss :
    let ob := art17p2PostUseObligations .established .negated
    ob.mustReturnOrRestore = .established ∧
    ob.mustPayFee = .established ∧
    ob.mustCompensateLoss = .negated := by
  decide

/-- 第 17 条第 2 款补偿义务成立当且仅当已核定造成损失，与任务完成状态无关。 -/
theorem art17p2_loss_triggers_compensation (completed loss : FactStatus) :
    (art17p2PostUseObligations completed loss).mustCompensateLoss = .established ↔
      loss = .established := by
  rfl

/-- 第 18 条明列可被提请提供免检等便利的两类口岸/出入境机关（不含“等机关”开放兜底）。 -/
@[legal_model, legal_non_action] inductive InspectionExemptionAgency where
  /-- 海关。 -/
  | customs
  /-- 出入境边防检查机关。 -/
  | exitEntryBorderInspection
  deriving DecidableEq, Repr

/-- 第 18 条：国家情报工作机构提请海关、出入境边防检查等机关提供免检等便利的前提。 -/
@[legal_model] def art18ExemptionRequestEligible
    (requester : Option IntelligenceAgency)
    (target : Option InspectionExemptionAgency)
    (workNeed followsRegulations : FactStatus) : FactStatus :=
  let reqStatus : FactStatus :=
    match requester with
    | none => .undetermined
    | some _ => .established
  let tgtStatus : FactStatus :=
    match target with
    | none => .undetermined
    | some _ => .established
  FactStatus.all [reqStatus, tgtStatus, workNeed, followsRegulations]

@[legal_source] def sourceArt18p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 18, "1"⟩
  quotation := "国家情报工作机构根据工作需要，按照国家有关规定，可以提请海关、出入境边防检查等机关提供免检等便利。"

@[legal_model] def inspectionExemptionAgencyScope : LegalModel (List InspectionExemptionAgency) :=
  ⟨{ source := sourceArt18p1
     methods := [.literal]
     conclusion := "第 18 条明列海关与出入境边防检查两类协助提供免检便利的机关。"
     scopeNote := "原文“等机关”属开放兜底，需另依国家有关规定核定，本枚举不自动扩张。" },
   [.customs, .exitEntryBorderInspection]⟩

@[legal_model] def inspectionExemptionAgencyMapping :
    LegalModel.EnumerationMapping inspectionExemptionAgencyScope :=
  { entries :=
      [("海关", [.customs]),
       ("出入境边防检查", [.exitEntryBorderInspection])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art18Binding :
    LegalModel (Option IntelligenceAgency → Option InspectionExemptionAgency → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt18p1
     methods := [.literal]
     conclusion := "国家情报工作机构根据工作需要并按国家有关规定，可以向明列机关提请提供免检等便利（属提请协作权而非单方免检决定权）。"
     scopeNote := "仅核验提请主体、明列受请机关及法定前置条件，不包含“等机关”的扩展认定。"
     externalFacts := ["提请机构身份、工作需要及是否符合国家有关规定。"] },
   art18ExemptionRequestEligible⟩

/-- 第 18 条充要定理：向明列机关提请免检便利前提成立，当且仅当提请主体、受请机关已核定且工作需要与国家有关规定均成立。 -/
theorem art18_request_iff (req : Option IntelligenceAgency)
    (tgt : Option InspectionExemptionAgency) (need reg : FactStatus) :
    art18ExemptionRequestEligible req tgt need reg = .established ↔
      req.isSome = true ∧ tgt.isSome = true ∧ need = .established ∧ reg = .established := by
  cases req with
  | none =>
    cases tgt with
    | none => cases need <;> cases reg <;> decide
    | some t => cases t <;> cases need <;> cases reg <;> decide
  | some r =>
    cases tgt with
    | none => cases r <;> cases need <;> cases reg <;> decide
    | some t => cases r <;> cases t <;> cases need <;> cases reg <;> decide

/-! ## 四、内部保密客体与保障救济边界（第 19、23、24、25 条） -/

/-- 第 19 条与第 31 条明列禁止国家情报工作机构及其工作人员泄露的三类信息/秘密客体。 -/
@[legal_model, legal_non_action] inductive ProtectedSecretKind where
  /-- 国家秘密。 -/
  | stateSecret
  /-- 商业秘密。 -/
  | tradeSecret
  /-- 个人信息。 -/
  | personalInfo
  deriving DecidableEq, Repr

/-- 第 19 条：国家情报工作机构及其工作人员均不得泄露上述三类秘密或信息。 -/
@[legal_model] def art19InternalDisclosureProhibited (_kind : ProtectedSecretKind) : Bool := true

/-- 第 29 条：外部行政拘留/警告罚则仅针对泄露“与国家情报工作有关的国家秘密”，不含商业秘密与个人信息。 -/
@[legal_model] def art29AdminDetentionCoversSecret : ProtectedSecretKind → Bool
  | .stateSecret => true
  | .tradeSecret => false
  | .personalInfo => false

@[legal_source] def sourceArt19p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 19, "1"⟩
  quotation := "国家情报工作机构及其工作人员应当严格依法办事，不得超越职权、滥用职权，不得侵犯公民和组织的合法权益，不得利用职务便利为自己或者他人谋取私利，不得泄露国家秘密、商业秘密和个人信息。"

@[legal_source] def sourceArt29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 29, "1"⟩
  quotation := "泄露与国家情报工作有关的国家秘密的，由国家情报工作机构建议相关单位给予处分或者由国家安全机关、公安机关处警告或者十五日以下拘留；构成犯罪的，依法追究刑事责任。"

@[legal_source] def sourceArt7p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 7, "1"⟩
  quotation := "任何组织和公民都应当依法支持、协助和配合国家情报工作，保守所知悉的国家情报工作秘密。"

@[legal_model] def protectedSecretKindScope : LegalModel (List ProtectedSecretKind) :=
  ⟨{ source := sourceArt19p1
     methods := [.literal]
     conclusion := "第 19 条明确列举禁止内部工作人员泄露的三类客体：国家秘密、商业秘密和个人信息。"
     scopeNote := "第 29 条行政拘留罚则仅覆盖其中与国家情报工作有关的“国家秘密”，不直接扩展至商业秘密和个人信息。" },
   [.stateSecret, .tradeSecret, .personalInfo]⟩

@[legal_model] def protectedSecretKindMapping :
    LegalModel.EnumerationMapping protectedSecretKindScope :=
  { entries :=
      [("国家秘密", [.stateSecret]),
       ("商业秘密", [.tradeSecret]),
       ("个人信息", [.personalInfo])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def secrecyScopeComparisonBinding :
    LegalModel ((ProtectedSecretKind → Bool) × (ProtectedSecretKind → Bool)) :=
  ⟨{ source := sourceArt19p1
     methods := [.literal, .systematic]
     conclusion := "内部人员保密红线（第 19 条）涵盖国家秘密、商业秘密和个人信息三类，而第 29 条行政警告/拘留罚则仅针对泄露与国家情报工作有关的国家秘密。"
     scopeNote := "外部主体泄露商业秘密或个人信息须另依《反不正当竞争法》《个人信息保护法》《民法典》等处理；另第 7 条第 1 款“国家情报工作秘密”与第 29 条“国家秘密”之间存在口径差异，留待法学复核。"
     supporting :=
       [⟨sourceArt29p1, .relatedProvision, "第 29 条将建议处分、警告或十五日以下拘留的客体限定为“与国家情报工作有关的国家秘密”。"⟩,
        ⟨sourceArt7p1, .relatedProvision, "第 7 条第 1 款规定公民和组织应当保守“所知悉的国家情报工作秘密”。"⟩] },
   (art19InternalDisclosureProhibited, art29AdminDetentionCoversSecret)⟩

/-- 保密客体不对称定理：第 19 条对内部主体覆盖全部三类客体，而第 29 条行政拘留罚则仅覆盖国家秘密，不覆盖商业秘密与个人信息。 -/
theorem art19_vs_art29_secret_scope_asymmetry :
    (∀ k : ProtectedSecretKind, art19InternalDisclosureProhibited k = true) ∧
    art29AdminDetentionCoversSecret .stateSecret = true ∧
    art29AdminDetentionCoversSecret .tradeSecret = false ∧
    art29AdminDetentionCoversSecret .personalInfo = false := by
  refine ⟨fun k => by cases k <;> rfl, rfl, rfl, rfl⟩

/-- 第 23 条人身安全保护、营救规则涉及的人员身份分类。 -/
@[legal_model, legal_non_action] inductive ProtectionEligibleRole where
  /-- 国家情报工作机构工作人员（因执行任务）。 -/
  | agencyStaff
  /-- 与国家情报工作机构建立合作关系的人员（因协助国家情报工作）。 -/
  | cooperativePersonnel
  /-- 未建立合作关系而依第 7、14 条履行一般协助义务的普通公民（不在第 23 条明列范围内）。 -/
  | generalAssistingCitizen
  deriving DecidableEq, Repr

attribute [legal_auxiliary "未建立第12条合作关系而履行一般协助义务的普通公民不在第23条明列主体范围内，用作第23条与第7条/第25条主体范围差异对照反例"]
  ProtectionEligibleRole.generalAssistingCitizen

/-- 第 23 条明列的人身安全受威胁对象。 -/
@[legal_model, legal_non_action] inductive ThreatenedPerson where
  /-- 本人。 -/
  | self
  /-- 近亲属。 -/
  | closeRelative
  deriving DecidableEq, Repr

/-- 第 23 条：国家有关部门采取必要措施予以保护、营救的法定触发判定。
仅覆盖工作人员（因执行任务）与建立合作关系的人员（因协助国家情报工作）之本人或近亲属；
一般未建立合作关系的协助公民不在第 23 条明列触发范围内（`.negated`）。 -/
@[legal_model] def art23ProtectionDutyTriggered
    (role : Option ProtectionEligibleRole)
    (target : Option ThreatenedPerson)
    (causalLinkToWork personalSafetyThreatened : FactStatus) : FactStatus :=
  let roleStatus : FactStatus :=
    match role with
    | none => .undetermined
    | some .agencyStaff => .established
    | some .cooperativePersonnel => .established
    | some .generalAssistingCitizen => .negated
  let targetStatus : FactStatus :=
    match target with
    | none => .undetermined
    | some _ => .established
  FactStatus.all [roleStatus, targetStatus, causalLinkToWork, personalSafetyThreatened]

@[legal_source] def sourceArt23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 23, "1"⟩
  quotation := "国家情报工作机构工作人员因执行任务，或者与国家情报工作机构建立合作关系的人员因协助国家情报工作，其本人或者近亲属人身安全受到威胁时，国家有关部门应当采取必要措施，予以保护、营救。"

@[legal_source] def sourceArt7p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 7, "2"⟩
  quotation := "国家对支持、协助和配合国家情报工作的个人和组织给予保护。"

@[legal_model] def protectionRoleScope : LegalModel (List ProtectionEligibleRole) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal]
     conclusion := "第 23 条将人身安全保护、营救的直接适用主体明列为工作人员及与国家情报工作机构建立合作关系的人员。"
     scopeNote := "一般未建立第 12 条合作关系的协助公民能否类推适用第 23 条营救义务或仅依第 7 条第 2 款获得一般保护，属待法学复核的解释空白。"
     supporting := [⟨sourceArt7p2, .relatedProvision, "第 7 条第 2 款对一般支持、协助和配合国家情报工作的个人和组织作原则性保护规定。"⟩] },
   [.agencyStaff, .cooperativePersonnel]⟩

@[legal_model] def protectionRoleMapping :
    LegalModel.EnumerationMapping protectionRoleScope :=
  { entries :=
      [("国家情报工作机构工作人员", [.agencyStaff]),
       ("与国家情报工作机构建立合作关系的人员", [.cooperativePersonnel])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def threatenedPersonScope : LegalModel (List ThreatenedPerson) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal]
     conclusion := "第 23 条受保护的受威胁对象涵盖本人与近亲属。"
     scopeNote := "“近亲属”具体外延按本法及配套行政/刑事规范核定，不跨法强行统一。" },
   [.self, .closeRelative]⟩

@[legal_model] def threatenedPersonMapping :
    LegalModel.EnumerationMapping threatenedPersonScope :=
  { entries :=
      [("本人", [.self]),
       ("近亲属", [.closeRelative])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art23Binding :
    LegalModel (Option ProtectionEligibleRole → Option ThreatenedPerson → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal]
     conclusion := "当工作人员因执行任务或合作关系人员因协助国家情报工作导致本人或近亲属人身安全受威胁时，国家有关部门负有保护、营救义务。"
     scopeNote := "仅建模第 23 条文本明列触发条件，一般协助公民的保护路径留待与第 7 条第 2 款衔接复核。"
     externalFacts := ["人员身份及合作关系状态、与情报工作的因果关联以及人身安全受威胁事实。"] },
   art23ProtectionDutyTriggered⟩

/-- 第 23 条充要定理：保护营救义务成立，当且仅当主体为工作人员或合作关系人员、对象为本人或近亲属、具备工作因果关联且人身安全受威胁。 -/
theorem art23_protection_iff (role : Option ProtectionEligibleRole)
    (target : Option ThreatenedPerson) (causal threat : FactStatus) :
    art23ProtectionDutyTriggered role target causal threat = .established ↔
      (role = some .agencyStaff ∨ role = some .cooperativePersonnel) ∧
      target.isSome = true ∧ causal = .established ∧ threat = .established := by
  cases role with
  | none =>
    cases target with
    | none => cases causal <;> cases threat <;> decide
    | some t => cases t <;> cases causal <;> cases threat <;> decide
  | some r =>
    cases target with
    | none => cases r <;> cases causal <;> cases threat <;> decide
    | some t => cases r <;> cases t <;> cases causal <;> cases threat <;> decide

/-- 第 23 条主体边界定理：未建立合作关系的一般协助公民不直接触发第 23 条明列营救条款（反映与第 7 条第 2 款的口径差异）。 -/
theorem art23_general_citizen_outside_literal_scope
    (target : Option ThreatenedPerson) (causal threat : FactStatus) :
    art23ProtectionDutyTriggered (some .generalAssistingCitizen) target causal threat = .negated := by
  cases target with
  | none => cases causal <;> cases threat <;> decide
  | some t => cases t <;> cases causal <;> cases threat <;> decide

/-- 第 24 条第 2 款（2018-04-27 修正版）明列协助安置工作的八个政府部门。 -/
@[legal_model, legal_non_action] inductive ResettlementDepartment where
  | publicSecurity
  | civilAffairs
  | finance
  | health
  | education
  | hrSocialSecurity
  | veteransAffairs
  | healthcareSecurity
  deriving DecidableEq, Repr

@[legal_source] def sourceArt24p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 24, "2"⟩
  quotation := "公安、民政、财政、卫生、教育、人力资源社会保障、退役军人事务、医疗保障等有关部门以及国有企业事业单位应当协助国家情报工作机构做好安置工作。"

@[legal_model] def resettlementDeptScope2018 : LegalModel (List ResettlementDepartment) :=
  ⟨{ source := sourceArt24p2
     methods := [.literal, .historical]
     conclusion := "2018-04-27 修正后的第 24 条第 2 款明列八类政府部门（较 2017 年原版新增退役军人事务、医疗保障两部门并将人力资源和社会保障调整为人力资源社会保障）负有协助安置义务。"
     scopeNote := "仅覆盖本款明列八类政府部门；“等有关部门”及“国有企业事业单位”另按实务核定。"
     supporting := [⟨sourceAmendment2018, .historicalText, "2018 年修正决定将原“人力资源和社会保障”修改为“人力资源社会保障、退役军人事务、医疗保障”。"⟩] },
   [.publicSecurity, .civilAffairs, .finance, .health, .education,
    .hrSocialSecurity, .veteransAffairs, .healthcareSecurity]⟩

@[legal_model] def resettlementDeptMapping2018 :
    LegalModel.EnumerationMapping resettlementDeptScope2018 :=
  { entries :=
      [("公安", [.publicSecurity]),
       ("民政", [.civilAffairs]),
       ("财政", [.finance]),
       ("卫生", [.health]),
       ("教育", [.education]),
       ("人力资源社会保障", [.hrSocialSecurity]),
       ("退役军人事务", [.veteransAffairs]),
       ("医疗保障", [.healthcareSecurity])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 24 条第 2 款 2018 修正版部门计数与新增部门确认定理。 -/
theorem art24p2_2018_departments_count :
    resettlementDeptScope2018.expected.length = 8 ∧
    .veteransAffairs ∈ resettlementDeptScope2018.expected ∧
    .healthcareSecurity ∈ resettlementDeptScope2018.expected := by
  decide

/-- 第 25 条第 1 款：因开展或支持、协助、配合国家情报工作导致伤残或者牺牲、死亡的人员，给予相应抚恤优待。 -/
@[legal_model] def art25p1PensionEligible
    (conductingOrAssistingIntel injuredOrDeceased : FactStatus) : FactStatus :=
  FactStatus.and conductingOrAssistingIntel injuredOrDeceased

/-- 第 25 条第 2 款：个人和组织因支持、协助和配合国家情报工作导致财产损失的，按照国家有关规定给予补偿。 -/
@[legal_model] def art25p2PropertyCompEligible
    (assistingIntel propertyLossCaused : FactStatus) : FactStatus :=
  FactStatus.and assistingIntel propertyLossCaused

@[legal_source] def sourceArt25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 25, "1"⟩
  quotation := "对因开展国家情报工作或者支持、协助和配合国家情报工作导致伤残或者牺牲、死亡的人员，按照国家有关规定给予相应的抚恤优待。"

@[legal_source] def sourceArt25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 25, "2"⟩
  quotation := "个人和组织因支持、协助和配合国家情报工作导致财产损失的，按照国家有关规定给予补偿。"

@[legal_model] def art25Binding :
    LegalModel ((FactStatus → FactStatus → FactStatus) × (FactStatus → FactStatus → FactStatus)) :=
  ⟨{ source := sourceArt25p1
     methods := [.literal]
     conclusion := "第 25 条实行人身伤亡抚恤优待（第 1 款）与支持协助财产损失补偿（第 2 款）双轨救济，涵盖一般支持、协助和配合主体，不以建立合作关系为前提。"
     scopeNote := "仅核验救济资格触发前提，具体抚恤与补偿标准依国家有关规定核定。"
     supporting := [⟨sourceArt25p2, .relatedProvision, "第 25 条第 2 款规定个人和组织因支持、协助和配合国家情报工作导致财产损失的补偿。"⟩]
     externalFacts := ["开展/协助行为与伤残牺牲或财产损失之间的因果关系。"] },
   (art25p1PensionEligible, art25p2PropertyCompEligible)⟩

/-- 第 25 条双轨救济充要定理：抚恤优待与财产损失补偿均须同时查明行为关联与损害后果，缺证保持未定。 -/
theorem art25_relief_iff (act harm : FactStatus) :
    (art25p1PensionEligible act harm = .established ↔ act = .established ∧ harm = .established) ∧
    (art25p2PropertyCompEligible act harm = .established ↔ act = .established ∧ harm = .established) := by
  cases act <;> cases harm <;> decide

/-! ## 五、第四章法律责任分流、15 日拘留上界与处罚主体不对称（第 28–31 条） -/

/-- 第 28、29 条行政警告/拘留处罚决定机关对照类型。 -/
@[legal_model, legal_non_action] inductive PenaltyAuthority where
  /-- 国家安全机关（具行政警告/拘留处罚权）。 -/
  | stateSecurity
  /-- 公安机关（具行政警告/拘留处罚权）。 -/
  | publicSecurity
  /-- 军队情报机构（属第 5 条国家情报工作机构，但不具第 28、29 条行政警告/拘留处罚权）。 -/
  | militaryIntel
  deriving DecidableEq, Repr

attribute [legal_auxiliary "军队情报机构属第5条国家情报工作机构，但不在第28、29条行政警告/拘留处罚机关明列范围内，用于刻画主体权限不对称"]
  PenaltyAuthority.militaryIntel

/-- 第 28、29 条行政警告/拘留处罚权限判定。 -/
@[legal_model] def art28_29HasAdminPenaltyPower : PenaltyAuthority → Bool
  | .stateSecurity => true
  | .publicSecurity => true
  | .militaryIntel => false

/-- 第 28、29 条“十五日以下拘留”合法天数校验：正整数闭区间 `[1, 15]` 日。 -/
@[legal_model] def art28_29DetentionDaysValid (days : Nat) : Bool :=
  decide (1 ≤ days ∧ days ≤ 15)

/-- 第 28、29 条行政拘留决定综合合法性门控：须同时满足处罚机关适格、构成违法行为、未转入单轨刑事替代争议前且天数在 1–15 日闭区间内。 -/
@[legal_model] def art28_29DetentionAuthorized
    (auth : Option PenaltyAuthority) (violation : FactStatus)
    (days : Option Nat) : FactStatus :=
  let authStatus : FactStatus :=
    match auth with
    | none => .undetermined
    | some a => FactStatus.ofBool (art28_29HasAdminPenaltyPower a)
  let daysStatus : FactStatus :=
    match days with
    | none => .undetermined
    | some d => FactStatus.ofBool (art28_29DetentionDaysValid d)
  FactStatus.all [authStatus, violation, daysStatus]

/-- 第 28–31 条四类法定违法违纪行为分轨。 -/
@[legal_model, legal_non_action] inductive OffenseTrack where
  /-- 第 28 条：阻碍国家情报工作机构及其工作人员依法开展情报工作。 -/
  | obstructIntelligence
  /-- 第 29 条：泄露与国家情报工作有关的国家秘密。 -/
  | leakIntelStateSecret
  /-- 第 30 条：冒充国家情报工作机构工作人员或者其他相关人员实施招摇撞骗、诈骗、敲诈勒索等行为。 -/
  | impersonateFraud
  /-- 第 31 条：内部工作人员超越职权、滥用职权、侵权、谋私、泄密等违法违纪行为。 -/
  | internalMisconduct
  deriving DecidableEq, Repr

/-- 第 28–31 条明列的非刑事处置/处罚方式。 -/
@[legal_model, legal_non_action] inductive AdminSanctionKind where
  /-- 由国家情报工作机构建议相关单位给予处分（第 28、29 条）。 -/
  | recommendDiscipline
  /-- 由国家安全机关、公安机关处警告（第 28、29 条）。 -/
  | warning
  /-- 由国家安全机关、公安机关处十五日以下拘留（第 28、29 条）。 -/
  | detentionUpTo15Days
  /-- 依照《中华人民共和国治安管理处罚法》的规定处罚（第 30 条）。 -/
  | publicSecurityAdminLaw
  /-- 依法给予处分（第 31 条）。 -/
  | internalDiscipline
  deriving DecidableEq, Repr

/-- 第四章各条法律责任分流结果结构。 -/
@[legal_model] structure LiabilityDisposition where
  /-- 法定明列的非刑事处置/处罚方式列表。 -/
  availableAdminSanctions : List AdminSanctionKind
  /-- 本法直接规定的行政拘留天数上限（第 28、29 条为 `some 15`；第 30 条转致他法为 `none`；第 31 条无拘留为 `none`）。 -/
  directMaxDetentionDays : Option Nat
  /-- 本条原文是否直接规定行政罚款（第 28–31 条均未直接设罚款）。 -/
  directAdminFineInThisLaw : Bool
  /-- 构成犯罪时是否依法追究刑事责任。 -/
  criminalLiabilityIfCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第 28–31 条法律责任分流模型。 -/
@[legal_model] def chapter4Liability (track : OffenseTrack)
    (constitutesCrime : FactStatus) : LiabilityDisposition :=
  match track with
  | .obstructIntelligence | .leakIntelStateSecret =>
      { availableAdminSanctions := [.recommendDiscipline, .warning, .detentionUpTo15Days]
        directMaxDetentionDays := some 15
        directAdminFineInThisLaw := false
        criminalLiabilityIfCrime := constitutesCrime }
  | .impersonateFraud =>
      { availableAdminSanctions := [.publicSecurityAdminLaw]
        directMaxDetentionDays := none
        directAdminFineInThisLaw := false
        criminalLiabilityIfCrime := constitutesCrime }
  | .internalMisconduct =>
      { availableAdminSanctions := [.internalDiscipline]
        directMaxDetentionDays := none
        directAdminFineInThisLaw := false
        criminalLiabilityIfCrime := constitutesCrime }

@[legal_source] def sourceArt28p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 28, "1"⟩
  quotation := "违反本法规定，阻碍国家情报工作机构及其工作人员依法开展情报工作的，由国家情报工作机构建议相关单位给予处分或者由国家安全机关、公安机关处警告或者十五日以下拘留；构成犯罪的，依法追究刑事责任。"

@[legal_source] def sourceArt30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 30, "1"⟩
  quotation := "冒充国家情报工作机构工作人员或者其他相关人员实施招摇撞骗、诈骗、敲诈勒索等行为的，依照《中华人民共和国治安管理处罚法》的规定处罚；构成犯罪的，依法追究刑事责任。"

@[legal_source] def sourceArt31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_065", "2018-04-27", 31, "1"⟩
  quotation := "国家情报工作机构及其工作人员有超越职权、滥用职权，侵犯公民和组织的合法权益，利用职务便利为自己或者他人谋取私利，泄露国家秘密、商业秘密和个人信息等违法违纪行为的，依法给予处分；构成犯罪的，依法追究刑事责任。"

@[legal_model] def penaltyAuthorityScope : LegalModel (List PenaltyAuthority) :=
  ⟨{ source := sourceArt28p1
     methods := [.literal, .systematic]
     conclusion := "第 28、29 条将警告与十五日以下拘留的行政处罚权仅授予国家安全机关与公安机关，不包含第 5 条中的军队情报机构。"
     scopeNote := "军队情报机构仍可依两该条作为“国家情报工作机构”建议相关单位给予处分，但不得直接作出警告或十五日以下行政拘留决定。"
     supporting := [⟨sourceArt29p1, .relatedProvision, "第 29 条沿用相同的“国家安全机关、公安机关”处罚机关表述。"⟩] },
   [.stateSecurity, .publicSecurity]⟩

@[legal_model] def penaltyAuthorityMapping :
    LegalModel.EnumerationMapping penaltyAuthorityScope :=
  { entries :=
      [("国家安全机关", [.stateSecurity]),
       ("公安机关", [.publicSecurity])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def offenseTrackScope : LegalModel (List OffenseTrack) :=
  ⟨{ source := sourceArt28p1
     methods := [.literal, .systematic]
     conclusion := "第四章第 28–31 条分别规制阻碍情报工作、泄露情报国家秘密、冒充工作人员实施欺诈勒索及内部违法违纪四类行为。"
     scopeNote := "四类行为各自对应不同处置路径，竞合情形由外部法教义判断处理。"
     supporting :=
       [⟨sourceArt29p1, .relatedProvision, "第 29 条规制泄露与国家情报工作有关的国家秘密。"⟩,
        ⟨sourceArt30p1, .relatedProvision, "第 30 条规制冒充工作人员或相关人员实施招摇撞骗、诈骗、敲诈勒索等行为。"⟩,
        ⟨sourceArt31p1, .relatedProvision, "第 31 条规制内部机构及工作人员违法违纪行为。"⟩] },
   [.obstructIntelligence, .leakIntelStateSecret, .impersonateFraud, .internalMisconduct]⟩

@[legal_model] def offenseTrackMapping :
    LegalModel.EnumerationMapping offenseTrackScope :=
  { entries :=
      [("阻碍国家情报工作", [.obstructIntelligence]),
       ("泄露与国家情报工作有关的国家秘密", [.leakIntelStateSecret]),
       ("冒充国家情报工作机构工作人员", [.impersonateFraud]),
       ("超越职权、滥用职权", [.internalMisconduct])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def adminSanctionScope : LegalModel (List AdminSanctionKind) :=
  ⟨{ source := sourceArt28p1
     methods := [.literal, .systematic]
     conclusion := "第 28–31 条共明列五种非刑事处置/处罚形态：建议相关单位给予处分、警告、十五日以下拘留、转致治安管理处罚法处罚及内部依法给予处分。"
     scopeNote := "第 28、29 条原文均未直接规定行政罚款；第 30 条是否适用罚款取决于《治安管理处罚法》具体条款。"
     supporting :=
       [⟨sourceArt29p1, .relatedProvision, "第 29 条沿用建议处分、警告或十五日以下拘留三项处置。"⟩,
        ⟨sourceArt30p1, .relatedProvision, "第 30 条转致《治安管理处罚法》规定处罚。"⟩,
        ⟨sourceArt31p1, .relatedProvision, "第 31 条对内部违法违纪适用依法给予处分。"⟩] },
   [.recommendDiscipline, .warning, .detentionUpTo15Days, .publicSecurityAdminLaw, .internalDiscipline]⟩

@[legal_model] def adminSanctionMapping :
    LegalModel.EnumerationMapping adminSanctionScope :=
  { entries :=
      [("建议相关单位给予处分", [.recommendDiscipline]),
       ("警告", [.warning]),
       ("十五日以下拘留", [.detentionUpTo15Days]),
       ("依照《中华人民共和国治安管理处罚法》的规定处罚", [.publicSecurityAdminLaw]),
       ("依法给予处分", [.internalDiscipline])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def chapter4Binding :
    LegalModel ((PenaltyAuthority → Bool) × (Nat → Bool) ×
      (Option PenaltyAuthority → FactStatus → Option Nat → FactStatus) ×
      (OffenseTrack → FactStatus → LiabilityDisposition)) :=
  ⟨{ source := sourceArt28p1
     methods := [.literal, .systematic]
     conclusion := "第 28、29 条由国安或公安机关处警告或 1–15 日拘留（军队情报机构无此处罚权且两该条均不设直接罚款）；第 30 条转致《治安管理处罚法》；第 31 条对内部违法违纪依法给予处分；四条构成犯罪均依法追究刑事责任。"
     scopeNote := "“十五日以下”按中国行政处罚通行解释含本数（闭区间 [1, 15]）；构成犯罪时行刑衔接与移送程序依外部刑事诉讼与行政处罚规范。"
     supporting :=
       [⟨sourceArt29p1, .relatedProvision, "第 29 条泄露与国家情报工作有关的国家秘密罚则。"⟩,
        ⟨sourceArt30p1, .relatedProvision, "第 30 条冒充欺诈勒索转致《治安管理处罚法》。"⟩,
        ⟨sourceArt31p1, .relatedProvision, "第 31 条内部机构及工作人员违法违纪处分。"⟩]
     assumptions := ["行政拘留以整日计量，最低 1 日，最高含本数 15 日。"]
     externalFacts := ["违法行为事实、执法机关身份、拟定拘留天数以及是否构成犯罪。"] },
   (art28_29HasAdminPenaltyPower, art28_29DetentionDaysValid,
    art28_29DetentionAuthorized, chapter4Liability)⟩

/-- 第 28、29 条拘留天数充要定理：拘留天数合法，当且仅当落在闭区间 `[1, 15]` 内。 -/
theorem art28_29_detention_days_iff (d : Nat) :
    art28_29DetentionDaysValid d = true ↔ 1 ≤ d ∧ d ≤ 15 := by
  simp [art28_29DetentionDaysValid, decide_eq_true_eq]

/-- 第 28、29 条拘留决定充要定理：行政拘留决定合法，当且仅当决定机关为国家安全机关或公安机关、违法事实成立且拘留天数在 1 至 15 日之间。 -/
theorem art28_29_detention_authorized_iff (auth : Option PenaltyAuthority)
    (v : FactStatus) (days : Option Nat) :
    art28_29DetentionAuthorized auth v days = .established ↔
      (auth = some .stateSecurity ∨ auth = some .publicSecurity) ∧
      v = .established ∧ ∃ d, days = some d ∧ 1 ≤ d ∧ d ≤ 15 := by
  unfold art28_29DetentionAuthorized
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]
  cases auth with
  | none => simp
  | some a =>
    cases a with
    | militaryIntel => simp [art28_29HasAdminPenaltyPower, FactStatus.ofBool]
    | stateSecurity =>
      cases days with
      | none => simp [art28_29HasAdminPenaltyPower, FactStatus.ofBool]
      | some d =>
        simp only [art28_29HasAdminPenaltyPower, FactStatus.ofBool, Option.some.injEq,
          exists_eq_left', true_and, true_or]
        cases h : art28_29DetentionDaysValid d
        · simp only [reduceCtorEq, and_false, false_iff, not_and]
          intro _ h1 h15
          have : art28_29DetentionDaysValid d = true := (art28_29_detention_days_iff d).mpr ⟨h1, h15⟩
          rw [h] at this
          cases this
        · simp only [and_true, iff_self_and]
          exact fun _ => (art28_29_detention_days_iff d).mp h
    | publicSecurity =>
      cases days with
      | none => simp [art28_29HasAdminPenaltyPower, FactStatus.ofBool]
      | some d =>
        simp only [art28_29HasAdminPenaltyPower, FactStatus.ofBool, Option.some.injEq,
          exists_eq_left', true_and, or_true]
        cases h : art28_29DetentionDaysValid d
        · simp only [reduceCtorEq, and_false, false_iff, not_and]
          intro _ h1 h15
          have : art28_29DetentionDaysValid d = true := (art28_29_detention_days_iff d).mpr ⟨h1, h15⟩
          rw [h] at this
          cases this
        · simp only [and_true, iff_self_and]
          exact fun _ => (art28_29_detention_days_iff d).mp h

/-- 主体权限不对称定理：军队情报机构虽属第 5 条国家情报工作机构，但不得依第 28、29 条作出行政拘留决定。 -/
theorem art28_29_military_intel_no_detention_power (v : FactStatus) (days : Option Nat) :
    art28_29DetentionAuthorized (some .militaryIntel) v days = .negated := by
  cases v <;> cases days <;> simp [art28_29DetentionAuthorized, art28_29HasAdminPenaltyPower,
    FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-- 第四章各条均未在本法原文直接设立行政罚款；第 28、29 条直接设 15 日拘留上限，而第 30、31 条不直接在本法设拘留上限。 -/
theorem chapter4_sanction_structure_split (t : OffenseTrack) (crime : FactStatus) :
    (chapter4Liability t crime).directAdminFineInThisLaw = false ∧
    (chapter4Liability t crime).criminalLiabilityIfCrime = crime ∧
    ((t = .obstructIntelligence ∨ t = .leakIntelStateSecret) ↔
      (chapter4Liability t crime).directMaxDetentionDays = some 15) := by
  cases t <;> cases crime <;> decide

/-- 第 30 条与第 31 条分流定理：第 30 条唯一非刑事路径为转致《治安管理处罚法》，第 31 条唯一非刑事路径为内部依法给予处分。 -/
theorem art30_vs_art31_non_criminal_path (crime : FactStatus) :
    (chapter4Liability .impersonateFraud crime).availableAdminSanctions = [.publicSecurityAdminLaw] ∧
    (chapter4Liability .internalMisconduct crime).availableAdminSanctions = [.internalDiscipline] := by
  cases crime <;> decide

/-! ## 六、关键边界回归样例 -/

/-- 第 15、16、17、23、28–29 条边界正反例与缺证未定回归。 -/
example :
    -- 第 15 条：缺严格批准信息为 .undetermined，未获批准为 .negated
    art15SpecialMeasureAuthorized (some .stateSecurity) .established .established .undetermined = .undetermined ∧
    art15SpecialMeasureAuthorized (some .stateSecurity) .established .established .negated = .negated ∧
    -- 第 16 条：已批准但未出示证件为 .negated，双要件齐备为 .established
    art16ActionAuthorized (some .inspectOrRetrieve) .established .established .established .negated = .negated ∧
    art16ActionAuthorized (some .inspectOrRetrieve) .established .established .established .established = .established ∧
    -- 第 17 条第 1 款：非紧急任务虽亮证亦为 .negated
    art17p1PassagePriorityEligible .established .negated .established = .negated ∧
    -- 第 23 条：合作关系人员近亲属受威胁触发保护，未知身份保留 .undetermined
    art23ProtectionDutyTriggered (some .cooperativePersonnel) (some .closeRelative) .established .established = .established ∧
    art23ProtectionDutyTriggered none (some .self) .established .established = .undetermined ∧
    -- 第 28、29 条拘留日数临界：0 日、16 日无效；1 日、15 日有效
    art28_29DetentionDaysValid 0 = false ∧
    art28_29DetentionDaysValid 1 = true ∧
    art28_29DetentionDaysValid 15 = true ∧
    art28_29DetentionDaysValid 16 = false := by
  decide

/-- 第 17 条第 2 款的三值边界：任务完成与造成损失分别决定各自对应的义务。 -/
theorem art17p2_obligation_statuses (completed loss : FactStatus) :
    let ob := art17p2PostUseObligations completed loss
    ob.mustReturnOrRestore = completed ∧ ob.mustPayFee = completed ∧
      ob.mustCompensateLoss = loss := by
  exact ⟨rfl, rfl, rfl⟩

example : (art17p2PostUseObligations .negated .established).mustCompensateLoss =
    .established := by decide

example : (art17p2PostUseObligations .undetermined .established).mustCompensateLoss =
    .established := by decide

example : (art17p2PostUseObligations .negated .undetermined).mustCompensateLoss =
    .undetermined := by decide

/-- 第 28、29 条的公安机关复用已登记的机关类别，不据此推定个案权限。 -/
@[legal_model, legal_organization_use] def penaltyAuthorityRefs :
    OrganizationReferences penaltyAuthorityMapping :=
  ⟨fun
    | .publicSecurity => some (.organizationType CnLaw.Semantics.OrganizationAuthority.publicSecurityType)
    | .stateSecurity | .militaryIntel => none⟩

end CnLaw.Semantics.NationalIntelligence

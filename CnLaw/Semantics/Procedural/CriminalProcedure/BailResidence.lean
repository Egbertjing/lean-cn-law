import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国刑事诉讼法》取保候审与监视居住
2018-10-26 修正施行，第67至69、71、73至75条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html

先查决定主体与事由，再查担保、违规与领款，最后查监视居住、地点及通知。
按同一人同一阶段核定，事实有争议传未定。条件成立不代表已经作出决定。
-/

namespace CnLaw.Semantics.CriminalProcedure.BailResidence
open CnLaw CnLaw.Organization FactStatus CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "三值析取成立的通用充要条件"]
private theorem eitherFact (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "仅在输入范围已核实时传递判断"]
def scopedFact (scope value : FactStatus) : FactStatus :=
  if scope = .established then value else .undetermined

@[legal_model] def agencies :
    LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 67 "1"
        "人民法院、人民检察院和公安机关"
     methods := [.literal]
     conclusion := "三类决定机关分别列入。"
     scopeNote := "仅标识各项，是否满足另核。" },
   [peopleCourtType, peopleProcuratorateType, publicSecurityType]⟩

@[legal_model] def agenciesTerms : LegalModel.EnumerationMapping agencies where
  entries := [("人民法院", [peopleCourtType]),
              ("人民检察院", [peopleProcuratorateType]),
              ("公安机关", [publicSecurityType])]

@[legal_model, legal_organization_use] def agencyRefs : OrganizationReferences agenciesTerms :=
  ⟨fun x => some (.organizationType x)⟩

-- 三个机关名称须各自指回相应的法定类别。
example : agencies.expected.map agencyRefs.referent =
    [some (.organizationType peopleCourtType), some (.organizationType peopleProcuratorateType),
     some (.organizationType publicSecurityType)] := rfl

/-- 按刑罚预测、社会危险性、人身情况及羁押期满区分四项。 -/
@[legal_model, legal_non_action] inductive BailGround where
  | minor | prison | personal | expiry
  deriving DecidableEq, Repr

@[legal_model] def bailGrounds :
    LegalModel (List BailGround) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 67 "1.1"
        "可能判处管制、拘役或者独立适用附加刑的；"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 67 "1.2"
        "可能判处有期徒刑以上刑罚，采取取保候审不致发生社会危险性的；", .relatedProvision, "第1款第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 67 "1.3"
        "患有严重疾病、生活不能自理，怀孕或者正在哺乳自己婴儿的妇女，采取取保候审不致发生社会危险性的；", .relatedProvision, "第1款第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 67 "1.4"
        "羁押期限届满，案件尚未办结，需要采取取保候审的。", .relatedProvision, "第1款第4项。"⟩]
     conclusion := "按刑罚预测、社会危险性、人身情况及羁押期满区分四项。"
     scopeNote := "仅标识各项，是否满足另核。" },
   [.minor, .prison, .personal, .expiry]⟩

@[legal_model] def bailGroundsTerms : LegalModel.EnumerationMapping bailGrounds where
  entries := [("可能判处管制、拘役或者独立适用附加刑的", [.minor]),
              ("可能判处有期徒刑以上刑罚，采取取保候审不致发生社会危险性的", [.prison]),
              ("患有严重疾病、生活不能自理，怀孕或者正在哺乳自己婴儿的妇女，采取取保候审不致发生社会危险性的", [.personal]),
              ("羁押期限届满，案件尚未办结，需要采取取保候审的", [.expiry])]
  termsPresent := by decide +kernel
  distinctTerms := by decide +kernel

/-- 第一项三种刑罚择一。病情按严重疾病且生活不能自理这一整体情形核定。 -/
@[legal_model] structure BailFacts where
  control : FactStatus
  criminalDetention : FactStatus
  independentSupplement : FactStatus
  prisonOrHigher : FactStatus
  safeOnBail : FactStatus
  illnessWithIncapacity : FactStatus
  pregnant : FactStatus
  nursingOwnInfant : FactStatus
  expired : FactStatus
  unfinished : FactStatus
  bailNeeded : FactStatus

@[legal_model] def bail :
    LegalModel (Option OrgType → FactStatus → BailFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 67 "1"
        "人民法院、人民检察院和公安机关对有下列情形之一的犯罪嫌疑人、被告人，可以取保候审："
     methods := [.literal]
     supporting := [
       ⟨bailGrounds.reading.source, .relatedProvision, "取保事由明细。"⟩]
     conclusion := "四项择一，第二、三项各须无社会危险性，第四项还须未结案并需要取保。"
     scopeNote := "仅核本款列举的机关对犯罪嫌疑人、被告人的取保事由，不决定个案管辖。"
     externalFacts := ["机关类别、对象身份、刑罚预测、人身状况、社会危险性及羁押期满后的办案需要。"] },
   fun org subject f =>
     let ground : BailGround → FactStatus
       | .minor => f.control.or (f.criminalDetention.or f.independentSupplement)
       | .prison => f.prisonOrHigher.and f.safeOnBail
       | .personal => (f.illnessWithIncapacity.or (f.pregnant.or f.nursingOwnInfant)).and f.safeOnBail
       | .expiry => f.expired.and (f.unfinished.and f.bailNeeded)
     if org.any (fun o => agencies.expected.contains o) then
       scopedFact subject (bailGrounds.expected.foldr (fun k r => (ground k).or r) .negated)
     else .undetermined⟩

theorem bail_listed_grounds (o : OrgType) (h : o ∈ agencies.expected) (f : BailFacts) :
    bail.expected (some o) .established f = .established ↔
      (f.control = .established ∨ f.criminalDetention = .established ∨
       f.independentSupplement = .established) ∨
      (f.prisonOrHigher = .established ∧ f.safeOnBail = .established) ∨
      ((f.illnessWithIncapacity = .established ∨ f.pregnant = .established ∨
        f.nursingOwnInfant = .established) ∧ f.safeOnBail = .established) ∨
      (f.expired = .established ∧ f.unfinished = .established ∧ f.bailNeeded = .established) := by
  simp [bail, h, scopedFact, bailGrounds, eitherFact, and_eq_established_iff]

theorem bail_scope_unresolved (o : OrgType) (s : FactStatus) (f : BailFacts)
    (h : o ∉ agencies.expected ∨ s ≠ .established) :
    bail.expected none s f = .undetermined ∧
    bail.expected (some o) s f = .undetermined := by
  rcases h with h | h <;> simp [bail, scopedFact, h]

/-- 同一决定的两种保证方式。 -/
@[legal_model, legal_non_action] inductive Security where
  | surety | deposit
  deriving DecidableEq, Repr

@[legal_model] def securities :
    LegalModel (List Security) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 68 "1"
        "提出保证人或者交纳保证金"
     methods := [.literal]
     conclusion := "同一决定的两种保证方式。"
     scopeNote := "仅标识各项，是否满足另核。" },
   [.surety, .deposit]⟩

@[legal_model] def securitiesTerms : LegalModel.EnumerationMapping securities where
  entries := [("提出保证人", [.surety]),
              ("交纳保证金", [.deposit])]

@[legal_model] def securityOrder :
    LegalModel (FactStatus → (Security → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 68 "1"
        "人民法院、人民检察院和公安机关决定对犯罪嫌疑人、被告人取保候审，应当责令犯罪嫌疑人、被告人提出保证人或者交纳保证金。"
     methods := [.literal]
     supporting := [
       ⟨securities.reading.source, .relatedProvision, "保证方式。"⟩]
     conclusion := "在已决定取保的场景核查是否恰好责令一种保证方式。"
     scopeNote := "同一人同一决定。并用不满足单选要求，不判断决定效力。"
     externalFacts := ["三机关已对法定对象决定取保、两种责令各是否存在。"] },
   fun decided order =>
     let one := securities.expected.foldr (fun k r => (order k).or r) .negated
     scopedFact decided (one.and ((order .surety).and (order .deposit)).not)⟩

theorem bail_single_security (f : Security → FactStatus) :
    securityOrder.expected .established f = .established ↔
      (f .surety = .established ∧ f .deposit = .negated) ∨
      (f .deposit = .established ∧ f .surety = .negated) := by
  simp only [securityOrder, securities, List.foldr, scopedFact, ite_true]
  cases f .surety <;> cases f .deposit <;> decide

/-- 无牵连、能力、权利与自由、住处与收入四项累计。 -/
@[legal_model, legal_non_action] inductive Qualification where
  | unrelated | capable | rights | means
  deriving DecidableEq, Repr

@[legal_model] def qualifications :
    LegalModel (List Qualification) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 69 "1.1"
        "与本案无牵连；"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 69 "1.2"
        "有能力履行保证义务；", .relatedProvision, "第1款第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 69 "1.3"
        "享有政治权利，人身自由未受到限制；", .relatedProvision, "第1款第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 69 "1.4"
        "有固定的住处和收入。", .relatedProvision, "第1款第4项。"⟩]
     conclusion := "无牵连、能力、权利与自由、住处与收入四项累计。"
     scopeNote := "仅标识各项，是否满足另核。" },
   [.unrelated, .capable, .rights, .means]⟩

@[legal_model] def qualificationsTerms : LegalModel.EnumerationMapping qualifications where
  entries := [("与本案无牵连", [.unrelated]),
              ("有能力履行保证义务", [.capable]),
              ("享有政治权利，人身自由未受到限制", [.rights]),
              ("有固定的住处和收入", [.means])]

@[legal_model] def surety :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 69 "1"
        "保证人必须符合下列条件："
     methods := [.literal]
     supporting := [
       ⟨qualifications.reading.source, .relatedProvision, "保证人条件。"⟩]
     conclusion := "每项均须满足，后两项各含两个必要事实。"
     scopeNote := "对拟任保证人核查资格，不确认已提出保证人。"
     externalFacts := ["无牵连、履行能力、政治权利、人身自由未受限、固定住处、收入。"] },
   fun unrelated able rights free home income =>
     let check : Qualification → FactStatus
       | .unrelated => unrelated
       | .capable => able
       | .rights => rights.and free
       | .means => home.and income
     qualifications.expected.foldr (fun k r => (check k).and r) .established⟩

theorem bail_surety_requirements (a b c d e f : FactStatus) :
    surety.expected a b c d e f = .established ↔
      a = .established ∧ b = .established ∧ (c = .established ∧ d = .established) ∧
      e = .established ∧ f = .established := by
  simp [surety, qualifications, and_eq_established_iff]

/-- 五项一般义务按违反的事项分别核查。 -/
@[legal_model, legal_non_action] inductive Duty where
  | travel | report | appearance | witness | evidence
  deriving DecidableEq, Repr

@[legal_model] def duties :
    LegalModel (List Duty) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "1.1"
        "未经执行机关批准不得离开所居住的市、县；"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "1.2"
        "住址、工作单位和联系方式发生变动的，在二十四小时以内向执行机关报告；", .relatedProvision, "第1款第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "1.3"
        "在传讯的时候及时到案；", .relatedProvision, "第1款第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "1.4"
        "不得以任何形式干扰证人作证；", .relatedProvision, "第1款第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "1.5"
        "不得毁灭、伪造证据或者串供。", .relatedProvision, "第1款第5项。"⟩]
     conclusion := "五项一般义务按违反的事项分别核查。"
     scopeNote := "仅标识各项，是否满足另核。" },
   [.travel, .report, .appearance, .witness, .evidence]⟩

@[legal_model] def dutiesTerms : LegalModel.EnumerationMapping duties where
  entries := [("未经执行机关批准不得离开所居住的市、县", [.travel]),
              ("住址、工作单位和联系方式发生变动的，在二十四小时以内向执行机关报告", [.report]),
              ("在传讯的时候及时到案", [.appearance]),
              ("不得以任何形式干扰证人作证", [.witness]),
              ("不得毁灭、伪造证据或者串供", [.evidence])]

/-- 已报告取变动至向执行机关报告的计入小时，尚未报告取截至核查时的计入小时。
以覆盖该时长所需的最小整数小时表示，不向下舍入。 -/
@[legal_model] structure Conduct where
  leftCityOrCounty : FactStatus
  approved : FactStatus
  changed : FactStatus
  hours : Option Nat
  summoned : FactStatus
  appearedInTime : FactStatus
  interfered : FactStatus
  destroyed : FactStatus
  forged : FactStatus
  colluded : FactStatus

@[legal_auxiliary "通用自然数严格超限判断，缺值保持未定"]
def exceeds (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some h => ofBool (decide (limit < h))

@[legal_model] def ordinaryBreach :
    LegalModel (Conduct → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "1"
        "被取保候审的犯罪嫌疑人、被告人应当遵守以下规定："
     methods := [.literal]
     supporting := [
       ⟨duties.reading.source, .relatedProvision, "一般义务。"⟩]
     conclusion := "任一违反即成立，变动后超过二十四小时才报告或仍未报告即超限。"
     scopeNote := "限被取保候审人。住址、工作单位、联系方式任一变动按事件分别核算。"
     externalFacts := ["离市县和执行机关批准、变动与计入小时、传讯到案、干扰作证、证据与串供事实。"] },
   fun f =>
     let breach : Duty → FactStatus
       | .travel => f.leftCityOrCounty.and f.approved.not
       | .report => f.changed.and (exceeds 24 f.hours)
       | .appearance => f.summoned.and f.appearedInTime.not
       | .witness => f.interfered
       | .evidence => f.destroyed.or (f.forged.or f.colluded)
     duties.expected.foldr (fun k r => (breach k).or r) .negated⟩

theorem bail_general_breach_iff (f : Conduct) :
    ordinaryBreach.expected f = .established ↔
      (f.leftCityOrCounty = .established ∧ f.approved.not = .established) ∨
      (f.changed = .established ∧ exceeds 24 f.hours = .established) ∨
      (f.summoned = .established ∧ f.appearedInTime.not = .established) ∨
      f.interfered = .established ∨ f.destroyed = .established ∨
      f.forged = .established ∨ f.colluded = .established := by
  simp [ordinaryBreach, duties, eitherFact, and_eq_established_iff]

/-- 按场所、人员、活动、证件区分可另行责令的事项。 -/
@[legal_model, legal_non_action] inductive Restriction where
  | place | person | activity | documents
  deriving DecidableEq, Repr

@[legal_model] def restrictions :
    LegalModel (List Restriction) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "2.1"
        "不得进入特定的场所；"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "2.2"
        "不得与特定的人员会见或者通信；", .relatedProvision, "第2款第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "2.3"
        "不得从事特定的活动；", .relatedProvision, "第2款第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "2.4"
        "将护照等出入境证件、驾驶证件交执行机关保存。", .relatedProvision, "第2款第4项。"⟩]
     conclusion := "按场所、人员、活动、证件区分可另行责令的事项。"
     scopeNote := "仅标识各项，是否满足另核。" },
   [.place, .person, .activity, .documents]⟩

@[legal_model] def restrictionsTerms : LegalModel.EnumerationMapping restrictions where
  entries := [("不得进入特定的场所", [.place]),
              ("不得与特定的人员会见或者通信", [.person]),
              ("不得从事特定的活动", [.activity]),
              ("将护照等出入境证件、驾驶证件交执行机关保存", [.documents])]

@[legal_model] def specialBreach :
    LegalModel ((Restriction → FactStatus) → (Restriction → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "2"
        "人民法院、人民检察院和公安机关可以根据案件情况，责令被取保候审的犯罪嫌疑人、被告人遵守以下一项或者多项规定："
     methods := [.literal]
     supporting := [
       ⟨restrictions.reading.source, .relatedProvision, "按命令适用的限制。"⟩]
     conclusion := "同一事项须有具体责令且行为违反其内容，任一项成立即触发。"
     scopeNote := "限被取保候审人，具体范围以各项命令为准。"
     externalFacts := ["逐项核实三机关的具体责令及相应行为，包括会见或通信、未按令交存证件。"] },
   fun ordered conduct =>
     restrictions.expected.foldr (fun k r => ((ordered k).and (conduct k)).or r) .negated⟩

theorem bail_matching_order (o c : Restriction → FactStatus) :
    specialBreach.expected o c = .established ↔
      ∃ k ∈ restrictions.expected, o k = .established ∧ c k = .established := by
  simp [specialBreach, restrictions, eitherFact, and_eq_established_iff]

example (c : Restriction → FactStatus) :
    specialBreach.expected (fun _ => .negated) c = .negated := by rfl

/-- 区分五种后续处理结果，保留具体选择。 -/
@[legal_model, legal_non_action] inductive Response where
  | repentance | newDeposit | surety | residence | arrest
  deriving DecidableEq, Repr

@[legal_model] def responses :
    LegalModel (List Response) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "3"
        "具结悔过，重新交纳保证金、提出保证人，或者监视居住、予以逮捕"
     methods := [.literal]
     conclusion := "区分五种后续处理结果，保留具体选择。"
     scopeNote := "仅标识各项，是否满足另核。" },
   [.repentance, .newDeposit, .surety, .residence, .arrest]⟩

@[legal_model] def responsesTerms : LegalModel.EnumerationMapping responses where
  entries := [("具结悔过", [.repentance]),
              ("重新交纳保证金", [.newDeposit]),
              ("提出保证人", [.surety]),
              ("监视居住", [.residence]),
              ("予以逮捕", [.arrest])]

@[legal_model] def forfeiture :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × List Response) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "3"
        "被取保候审的犯罪嫌疑人、被告人违反前两款规定，已交纳保证金的，没收部分或者全部保证金，并且区别情形，责令犯罪嫌疑人、被告人具结悔过，重新交纳保证金、提出保证人，或者监视居住、予以逮捕。"
     methods := [.literal]
     supporting := [
       ⟨ordinaryBreach.reading.source, .relatedProvision, "一般义务的违反。"⟩,
       ⟨specialBreach.reading.source, .relatedProvision, "具体责令的违反。"⟩]
     conclusion := "前两款任一违规且已交金才触发本款没收部分或全部保证金的审查，并列出须区别情形考虑的处理。"
     scopeNote := "第一分量只核没收前提。第二分量仅在前提确定时列出候选，不判没收比例、逮捕条件或无保证金时的其他处置。"
     externalFacts := ["被取保候审人身份、前两款分别有无违规、已交纳保证金。"] },
   fun subject general special paid =>
     let trigger := scopedFact subject ((general.or special).and paid)
     (trigger, if trigger = .established then responses.expected else [])⟩

theorem bail_forfeiture_trigger (s a b p : FactStatus) :
    (forfeiture.expected s a b p).1 = .established ↔
      s = .established ∧ (a = .established ∨ b = .established) ∧ p = .established := by
  cases s <;> simp [forfeiture, scopedFact, and_eq_established_iff, eitherFact]

theorem bail_response_screen (s a b p : FactStatus) :
    (forfeiture.expected s a b p).2 =
      if s = .established ∧ (a = .established ∨ b = .established) ∧ p = .established then
        [.repentance, .newDeposit, .surety, .residence, .arrest] else [] := by
  simp only [← bail_forfeiture_trigger s a b p]
  rfl

@[legal_model] def priorDetention :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 71 "4"
        "对违反取保候审规定，需要予以逮捕的，可以对犯罪嫌疑人、被告人先行拘留。"
     methods := [.literal]
     supporting := [
       ⟨ordinaryBreach.reading.source, .relatedProvision, "一般义务的违反。"⟩,
       ⟨specialBreach.reading.source, .relatedProvision, "具体责令的违反。"⟩]
     conclusion := "先行拘留的许可另须需要逮捕，不取决于交金。"
     scopeNote := "仅核本款许可，不作逮捕决定。"
     externalFacts := ["主体身份、两款违规、逮捕需要。"] },
   fun subject general special need => scopedFact subject ((general.or special).and need)⟩

theorem bail_detention_without_deposit (b : FactStatus) :
    (forfeiture.expected .established .established b .negated).1 = .negated ∧
    priorDetention.expected .established .established b .established = .established ∧
    priorDetention.expected .established .established b .negated = .negated := by
  cases b <;> decide

@[legal_model] def bankCollection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 73 "1"
        "犯罪嫌疑人、被告人在取保候审期间未违反本法第七十一条规定的，取保候审结束的时候，凭解除取保候审的通知或者有关法律文书到银行领取退还的保证金。"
     methods := [.literal]
     supporting := [
       ⟨ordinaryBreach.reading.source, .relatedProvision, "一般义务的违反。"⟩,
       ⟨specialBreach.reading.source, .relatedProvision, "具体责令的违反。"⟩]
     conclusion := "取保结束、两款均未违规且具备任一凭证时满足本条领取条件。"
     scopeNote := "限有已交保证金的取保对象，仅查本条，不判银行是否已付款或另案暂扣。"
     externalFacts := ["主体及已交金、取保结束、两款违规、解除通知和有关法律文书。"] },
   fun subjectPaid ended general special notice document =>
     scopedFact subjectPaid (ended.and ((general.or special).not.and (notice.or document)))⟩

theorem bail_collection_documents (e a b n d : FactStatus) :
    bankCollection.expected .established e a b n d = .established ↔
      e = .established ∧ (a = .negated ∧ b = .negated) ∧
      (n = .established ∨ d = .established) := by
  have h : (a.or b).not = .established ↔ a = .negated ∧ b = .negated := by
    cases a <;> cases b <;> decide
  simp [bankCollection, scopedFact, and_eq_established_iff, eitherFact, h]

/-- 区别病情、孕哺、唯一扶养人、更适宜和羁押期满五项。 -/
@[legal_model, legal_non_action] inductive ResidenceGround where
  | illness | maternity | carer | suitable | expiry
  deriving DecidableEq, Repr

@[legal_model] def residenceGrounds :
    LegalModel (List ResidenceGround) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 74 "1.1"
        "患有严重疾病、生活不能自理的；"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 74 "1.2"
        "怀孕或者正在哺乳自己婴儿的妇女；", .relatedProvision, "第1款第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 74 "1.3"
        "系生活不能自理的人的唯一扶养人；", .relatedProvision, "第1款第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 74 "1.4"
        "因为案件的特殊情况或者办理案件的需要，采取监视居住措施更为适宜的；", .relatedProvision, "第1款第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 74 "1.5"
        "羁押期限届满，案件尚未办结，需要采取监视居住措施的。", .relatedProvision, "第1款第5项。"⟩]
     conclusion := "区别病情、孕哺、唯一扶养人、更适宜和羁押期满五项。"
     scopeNote := "仅标识各项，是否满足另核。" },
   [.illness, .maternity, .carer, .suitable, .expiry]⟩

@[legal_model] def residenceGroundsTerms : LegalModel.EnumerationMapping residenceGrounds where
  entries := [("患有严重疾病、生活不能自理的", [.illness]),
              ("怀孕或者正在哺乳自己婴儿的妇女", [.maternity]),
              ("系生活不能自理的人的唯一扶养人", [.carer]),
              ("因为案件的特殊情况或者办理案件的需要，采取监视居住措施更为适宜的", [.suitable]),
              ("羁押期限届满，案件尚未办结，需要采取监视居住措施的", [.expiry])]

-- 同一行为记录若已足以触发没收审查，就不能同时满足第73条的未违规要求。
theorem bail_forfeiture_blocks_collection (f : Conduct) (o c : Restriction → FactStatus)
    (e n d : FactStatus)
    (h : (forfeiture.expected .established (ordinaryBreach.expected f)
      (specialBreach.expected o c) .established).1 = .established) :
    bankCollection.expected .established e (ordinaryBreach.expected f)
      (specialBreach.expected o c) n d = .negated := by
  have violation := (eitherFact _ _).mpr ((bail_forfeiture_trigger _ _ _ _).mp h).2.1
  simp only [bankCollection, violation, scopedFact, ite_true]
  cases e <;> rfl

/-- 第四项要求更适宜与法定原因有关，第五项的需要专指监视居住。 -/
@[legal_model] structure ResidenceFacts where
  illnessWithIncapacity : FactStatus
  pregnant : FactStatus
  nursingOwnInfant : FactStatus
  soleCarerOfDependent : FactStatus
  specialCircumstances : FactStatus
  caseNeeds : FactStatus
  moreSuitableForThatReason : FactStatus
  expired : FactStatus
  unfinished : FactStatus
  residenceNeeded : FactStatus

@[legal_model] def arrestRoute :
    LegalModel (FactStatus → ResidenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 74 "1"
        "人民法院、人民检察院和公安机关对符合逮捕条件，有下列情形之一的犯罪嫌疑人、被告人，可以监视居住："
     methods := [.literal]
     supporting := [
       ⟨residenceGrounds.reading.source, .relatedProvision, "监视居住事由明细。"⟩]
     conclusion := "符合逮捕条件与至少一个完整列举事由并存。"
     scopeNote := "核查三机关对法定对象适用第一款的实体条件。"
     externalFacts := ["逮捕条件、严重疾病且不能自理、孕哺、不能自理者的唯一扶养人、适宜性及期满情况。"] },
   fun arrest f =>
     let reason : ResidenceGround → FactStatus
       | .illness => f.illnessWithIncapacity
       | .maternity => f.pregnant.or f.nursingOwnInfant
       | .carer => f.soleCarerOfDependent
       | .suitable => (f.specialCircumstances.or f.caseNeeds).and f.moreSuitableForThatReason
       | .expiry => f.expired.and (f.unfinished.and f.residenceNeeded)
     arrest.and (residenceGrounds.expected.foldr (fun k r => (reason k).or r) .negated)⟩

theorem residence_arrest_route_iff (a : FactStatus) (f : ResidenceFacts) :
    arrestRoute.expected a f = .established ↔
      a = .established ∧ (f.illnessWithIncapacity = .established ∨
      (f.pregnant = .established ∨ f.nursingOwnInfant = .established) ∨
      f.soleCarerOfDependent = .established ∨
      ((f.specialCircumstances = .established ∨ f.caseNeeds = .established) ∧
        f.moreSuitableForThatReason = .established) ∨
      (f.expired = .established ∧ f.unfinished = .established ∧ f.residenceNeeded = .established)) := by
  simp [arrestRoute, residenceGrounds, and_eq_established_iff, eitherFact]

@[legal_model] def residence :
    LegalModel (FactStatus → FactStatus → ResidenceFacts → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 74 "2"
        "对符合取保候审条件，但犯罪嫌疑人、被告人不能提出保证人，也不交纳保证金的，可以监视居住。"
     methods := [.literal]
     supporting := [
       ⟨arrestRoute.reading.source, .relatedProvision, "以逮捕条件为前提的途径。"⟩,
       ⟨bail.reading.source, .relatedProvision, "取保候审条件。"⟩]
     conclusion := "第二款另开途径，须符合取保条件、不能提出保证人且不交金。"
     scopeNote := "核定三机关对犯罪嫌疑人或被告人的适用范围。不能提出与仅未提出有别。"
     externalFacts := ["主体范围、逮捕条件及第一款事实、取保条件、能否提出保证人、是否交金。"] },
   fun scope arrest facts eligible canProvide paid =>
     scopedFact scope ((arrestRoute.expected arrest facts).or
       (eligible.and (canProvide.not.and paid.not)))⟩

/-- 第74条两款任一路径均可独立使总判断成立。 -/
theorem residence_routes_established_iff (s a : FactStatus) (f : ResidenceFacts)
    (e c p : FactStatus) :
    residence.expected s a f e c p = .established ↔
      s = .established ∧
      ((a = .established ∧ (f.illnessWithIncapacity = .established ∨
        (f.pregnant = .established ∨ f.nursingOwnInfant = .established) ∨
        f.soleCarerOfDependent = .established ∨
        ((f.specialCircumstances = .established ∨ f.caseNeeds = .established) ∧
          f.moreSuitableForThatReason = .established) ∨
        (f.expired = .established ∧ f.unfinished = .established ∧ f.residenceNeeded = .established))) ∨
       (e = .established ∧ c = .negated ∧ p = .negated)) := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  cases s <;> simp [residence, scopedFact, eitherFact, residence_arrest_route_iff,
    and_eq_established_iff, hn]

/-- 适用范围已确认且两路各有至少一项必要条件被否定，才能排除。 -/
theorem residence_routes_negated_iff (s a : FactStatus) (f : ResidenceFacts)
    (e c p : FactStatus) :
    residence.expected s a f e c p = .negated ↔
      s = .established ∧
      (a = .negated ∨ (f.illnessWithIncapacity = .negated ∧
        (f.pregnant = .negated ∧ f.nursingOwnInfant = .negated) ∧
        f.soleCarerOfDependent = .negated ∧
        ((f.specialCircumstances = .negated ∧ f.caseNeeds = .negated) ∨
          f.moreSuitableForThatReason = .negated) ∧
        (f.expired = .negated ∨ f.unfinished = .negated ∨ f.residenceNeeded = .negated))) ∧
      (e = .negated ∨ c = .established ∨ p = .established) := by
  have ha (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  have hn (x : FactStatus) : x.not = .negated ↔ x = .established := by cases x <;> decide
  cases s <;> simp [residence, scopedFact, arrestRoute, residenceGrounds, or_eq_negated_iff, ha, hn]

/-- 范围未确认，或两路均未成立且至少一路待核时，总判断待核。 -/
theorem residence_routes_undetermined_iff (s a : FactStatus) (f : ResidenceFacts)
    (e c p : FactStatus) :
    residence.expected s a f e c p = .undetermined ↔
      let first := arrestRoute.expected a f
      let second := e.and (c.not.and p.not)
      s ≠ .established ∨
        (first = .undetermined ∧ second ≠ .established) ∨
        (second = .undetermined ∧ first ≠ .established) := by
  have h (x y : FactStatus) : x.or y = .undetermined ↔
      (x = .undetermined ∧ y ≠ .established) ∨ (y = .undetermined ∧ x ≠ .established) := by
    cases x <;> cases y <;> decide
  cases s <;> simp [residence, scopedFact, h]

-- 仅第一路：孕期且符合逮捕条件。若总函数只看取保路径，此例会误得否定。
example : residence.expected .established .established
    ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩ .negated .negated .negated = .established := rfl

-- 仅第二路、双否、第一路待核且第二路否定。
example (f : ResidenceFacts) :
    residence.expected .established .negated f .established .negated .negated = .established ∧
    residence.expected .established .negated f .negated .negated .negated = .negated ∧
    residence.expected .established .undetermined { f with illnessWithIncapacity := .established }
      .negated .negated .negated = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem residence_without_arrest (f : ResidenceFacts) (e c p : FactStatus) :
    residence.expected .established .negated f e c p = .established ↔
      e = .established ∧ c = .negated ∧ p = .negated := by
  have h : arrestRoute.expected .negated f = .negated := rfl
  simp only [residence, scopedFact, ite_true, h, eitherFact, and_eq_established_iff]
  cases c <;> cases p <;> simp [FactStatus.not]

example (f : ResidenceFacts) :
    residence.expected .established .negated f .established .undetermined .negated =
      .undetermined := by rfl

/-- 对拟选的同一地点核查两种禁用情形。批准专指上一级公安机关批准。 -/
@[legal_model] structure Site where
  noFixedHome : FactStatus
  nationalSecurity : FactStatus
  terrorism : FactStatus
  possibleObstruction : FactStatus
  higherPoliceApproval : FactStatus
  custodyFacility : FactStatus
  dedicatedCasePremises : FactStatus

@[legal_model] def designation :
    LegalModel (FactStatus → Site → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 75 "1"
        "监视居住应当在犯罪嫌疑人、被告人的住处执行；无固定住处的，可以在指定的居所执行。对于涉嫌危害国家安全犯罪、恐怖活动犯罪，在住处执行可能有碍侦查的，经上一级公安机关批准，也可以在指定的居所执行。但是，不得在羁押场所、专门的办案场所执行。"
     methods := [.literal]
     conclusion := "住处执行为原则。无固定住处或满足特别犯罪、可能有碍侦查及批准条件可指定，两类禁用场所均须排除。"
     scopeNote := "先给指定事由，再给所选地点是否通过本款审查。未核实监视居住适用范围时均未定。"
     externalFacts := ["监视居住适用范围、住所、涉嫌罪类、侦查影响、上一级公安机关批准与地点性质。"] },
   fun scope f =>
     let special := (f.nationalSecurity.or f.terrorism).and
       (f.possibleObstruction.and f.higherPoliceApproval)
     let basis := f.noFixedHome.or special
     (scopedFact scope basis,
      scopedFact scope (basis.and (f.custodyFacility.or f.dedicatedCasePremises).not))⟩

theorem residence_site_iff (f : Site) :
    (designation.expected .established f).2 = .established ↔
      (f.noFixedHome = .established ∨
        ((f.nationalSecurity = .established ∨ f.terrorism = .established) ∧
          f.possibleObstruction = .established ∧ f.higherPoliceApproval = .established)) ∧
      f.custodyFacility = .negated ∧ f.dedicatedCasePremises = .negated := by
  have h (a b : FactStatus) : (a.or b).not = .established ↔ a = .negated ∧ b = .negated := by
    cases a <;> cases b <;> decide
  simp [designation, scopedFact, eitherFact, and_eq_established_iff, h]

theorem residence_forbidden_site (f : Site) :
    designation.expected .established { f with noFixedHome := .established, custodyFacility := .established } = (.established, .negated) := by rfl

@[legal_model] def familyNotice :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 75 "2"
        "指定居所监视居住的，除无法通知的以外，应当在执行监视居住后二十四小时以内，通知被监视居住人的家属。"
     methods := [.literal]
     conclusion := "指定居所已经执行且可以通知时负通知义务。超过二十四小时才通知或届时以后仍未通知则超限。"
     scopeNote := "先核义务，再核违反时限。未超限不证明已经通知，无实际指定执行时不评价。"
     externalFacts := ["指定居所实际执行、无法通知的例外、从执行至通知家属或未通知时至核查的计入小时（向上取整）。"] },
   fun executed impossible hours =>
     (scopedFact executed impossible.not,
      scopedFact executed (impossible.not.and (exceeds 24 hours)))⟩

/-- 通知义务只取决于指定居所执行情况和无法通知的例外，与时长记录无关。 -/
theorem residence_notice_duty_eq (executed impossible : FactStatus) (hours : Option Nat) :
    (familyNotice.expected executed impossible hours).1 =
      if executed = .established then impossible.not else .undetermined := by rfl

theorem residence_notice_overdue (n : Nat) (x : FactStatus) :
    (familyNotice.expected .established x (some n)).2 = .established ↔
      x = .negated ∧ 24 < n := by
  by_cases h : 24 < n <;> cases x <;> simp [familyNotice, scopedFact, exceeds, ofBool, h] <;> decide

theorem residence_notice_exception (h : Option Nat) (x : FactStatus) :
    familyNotice.expected .established .established h = (.negated, .negated) ∧
    familyNotice.expected .negated x h = (.undetermined, .undetermined) ∧
    familyNotice.expected .undetermined x h = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

theorem residence_notice_clock (x : FactStatus) :
    familyNotice.expected .established x (some 0) = (x.not, .negated) ∧
    familyNotice.expected .established x (some 23) = (x.not, .negated) ∧
    familyNotice.expected .established x (some 24) = (x.not, .negated) ∧
    familyNotice.expected .established x (some 25) = (x.not, x.not) ∧
    familyNotice.expected .established x none = (x.not, x.not.and .undetermined) := by
  cases x <;> decide

/-- 固定其他行为均无违反，独立检验变动报告的时钟。 -/
theorem bail_change_clock (change : FactStatus) :
    let check := fun h => ordinaryBreach.expected
      ⟨.negated, .undetermined, change, h, .negated, .undetermined,
       .negated, .negated, .negated, .negated⟩
    check (some 0) = .negated ∧ check (some 23) = .negated ∧ check (some 24) = .negated ∧
    check (some 25) = change ∧ check none = change.and .undetermined := by
  cases change <;> decide

-- 主引和辅引均按条文顺序锁定，防止相邻款项错位。
example :
    [agencies.reading,
     bailGrounds.reading,
     bail.reading,
     securities.reading,
     securityOrder.reading,
     qualifications.reading,
     surety.reading,
     duties.reading,
     ordinaryBreach.reading,
     restrictions.reading,
     specialBreach.reading,
     responses.reading,
     forfeiture.reading,
     priorDetention.reading,
     bankCollection.reading,
     residenceGrounds.reading,
     arrestRoute.reading,
     residence.reading,
     designation.reading,
     familyNotice.reading].map (fun r =>
       (r.source :: r.supporting.map (·.source)).map (fun s =>
         (s.provision.article, s.provision.paragraph))) =
    [[(67, "1")],
     [(67, "1.1"), (67, "1.2"), (67, "1.3"), (67, "1.4")],
     [(67, "1"), (67, "1.1")],
     [(68, "1")],
     [(68, "1"), (68, "1")],
     [(69, "1.1"), (69, "1.2"), (69, "1.3"), (69, "1.4")],
     [(69, "1"), (69, "1.1")],
     [(71, "1.1"), (71, "1.2"), (71, "1.3"), (71, "1.4"), (71, "1.5")],
     [(71, "1"), (71, "1.1")],
     [(71, "2.1"), (71, "2.2"), (71, "2.3"), (71, "2.4")],
     [(71, "2"), (71, "2.1")],
     [(71, "3")],
     [(71, "3"), (71, "1"), (71, "2")],
     [(71, "4"), (71, "1"), (71, "2")],
     [(73, "1"), (71, "1"), (71, "2")],
     [(74, "1.1"), (74, "1.2"), (74, "1.3"), (74, "1.4"), (74, "1.5")],
     [(74, "1"), (74, "1.1")],
     [(74, "2"), (74, "1"), (67, "1")],
     [(75, "1")],
     [(75, "2")]] := rfl

end CnLaw.Semantics.CriminalProcedure.BailResidence

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国归侨侨眷权益保护法》身份、代表名额、财产和出境保障
1991-01-01 施行，2009-08-27 第二次修正。第2、6、7、11、13、15、18、19、27条选段。
国家信访局 https://www.gjxfj.gov.cn/gjxfj/xxgk/fgwj/flfg/webinfo/2016/03/1460585589853219.htm
配套实施办法（2004-07-01 施行）https://xzfg.moj.gov.cn/front/law/detail?LawID=89

先核对身份定义，再逐项判断具体保障。每次限同一人、同一关系或事件。
事实冲突或证据不足填未定。否定只回答特定要件，不推出一般免责或许可。
-/
namespace CnLaw.Semantics.ReturnedOverseasChinese.Safeguards
open CnLaw CnLaw.Organization CnLaw.Semantics

@[legal_auxiliary "三值析取的成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 国籍与国外定居在回国前核对，避免要求同时在两地定居。 -/
@[legal_model] def returned : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_003", "2009-08-27", 2, "1"⟩,
        "归侨是指回国定居的华侨。华侨是指定居在国外的中国公民。"⟩
     methods := [.literal]
     conclusion := "回国定居之前须具有华侨身份，短期回国不能代替定居。"
     scopeNote := "只判断定义，不代替身份认定程序。"
     externalFacts := ["原中国公民身份、国外定居、随后回国定居。"] },
   fun citizen abroad home => (citizen.and abroad).and home⟩

theorem returned_iff (c a h : FactStatus) :
    returned.expected c a h = .established ↔
      (c = .established ∧ a = .established) ∧ h = .established := by
  simp only [returned, FactStatus.and_eq_established_iff]

/-- 关系相对于同一华侨或归侨。“其他亲属”另查长期扶养。 -/
@[legal_model, legal_non_action] inductive Kin where
  | spouse | parent | child | childSpouse | sibling
  | paternalGrandparent | maternalGrandparent | sonsChild | daughtersChild | otherRelative
  deriving DecidableEq

@[legal_model] def kin : LegalModel (List Kin) :=
  ⟨{ source := returned.reading.source.atPosition 2 "3"
        "本法所称侨眷包括：华侨、归侨的配偶，父母，子女及其配偶，兄弟姐妹，祖父母、外祖父母，孙子女、外孙子女，以及同华侨、归侨有长期扶养关系的其他亲属。"
     methods := [.literal]
     conclusion := "其配偶承接子女，长期扶养仅限制其他亲属。"
     scopeNote := "列出关系类型，国内条件另查。" },
   [.spouse, .parent, .child, .childSpouse, .sibling, .paternalGrandparent,
    .maternalGrandparent, .sonsChild, .daughtersChild, .otherRelative]⟩

@[legal_model] def kinTerms : LegalModel.EnumerationMapping kin where
  entries := [("配偶", [.spouse]), ("父母", [.parent]), ("子女", [.child]),
    ("其配偶", [.childSpouse]), ("兄弟姐妹", [.sibling]), ("祖父母", [.paternalGrandparent]),
    ("外祖父母", [.maternalGrandparent]), ("孙子女", [.sonsChild]),
    ("外孙子女", [.daughtersChild]), ("有长期扶养关系的其他亲属", [.otherRelative])]

/-- 对每条主张的关系单独核实，不能把甲的扶养与乙的亲属关系合并。 -/
@[legal_model] def family :
    LegalModel (FactStatus → FactStatus → Kin → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := returned.reading.source.atPosition 2 "2" "侨眷是指华侨、归侨在国内的眷属。"
     supporting := [⟨kin.reading.source, .relatedProvision, "第3款细化眷属关系。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国内眷属须有对应的华侨或归侨，其他亲属还须具有长期扶养关系。"
     scopeNote := "只查所主张的一条身份路径，不判断原有身份保留或丧失。"
     externalFacts := ["关联人属华侨或归侨、眷属在国内、所称关系属实、长期扶养。"] },
   fun anchor domestic k related support =>
     ((anchor.and domestic).and related).and
       (if k = .otherRelative then support else .established)⟩

theorem family_iff (a d r s : FactStatus) (k : Kin) :
    family.expected a d k r s = .established ↔
      ((a = .established ∧ d = .established) ∧ r = .established) ∧
      (k = .otherRelative → s = .established) := by
  by_cases h : k = .otherRelative <;> simp [family, h, FactStatus.and_eq_established_iff]

theorem support_boundary (s : FactStatus) :
    family.expected .established .established .otherRelative .established s = s ∧
    family.expected .established .established .childSpouse .established s = .established := by
  cases s <;> decide

/-- 全国人大和地方人大分别对应具体机关与机关类别。 -/
@[legal_model, legal_non_action] inductive Congress where
  | national | local
  deriving DecidableEq

@[legal_model] def congresses : LegalModel (List Congress) :=
  ⟨{ source := returned.reading.source.atPosition 6 "1"
        "全国人民代表大会和归侨人数较多地区的地方人民代表大会应当有适当名额的归侨代表。"
     methods := [.literal]
     conclusion := "地区人数限定只修饰地方人大，名额专指归侨代表。"
     scopeNote := "不设人数阈值，不推算席位数。"
     externalFacts := ["人大类别及地区归侨人数是否较多。"] }, [.national, .local]⟩

@[legal_model] def congressTerms : LegalModel.EnumerationMapping congresses where
  entries := [("全国人民代表大会", [.national]), ("地方人民代表大会", [.local])]

@[legal_model, legal_organization_use] def congressRefs : OrganizationReferences congressTerms :=
  ⟨fun
    | .national => some (.organization OrganizationAuthority.npcOrgId)
    | .local => some (.organizationType Constitution.LocalOrgans.localCongressType)⟩

@[legal_model] def quota : LegalModel (Option Congress → FactStatus → FactStatus) :=
  ⟨congresses.reading, fun body many => match body with
    | some .national => .established
    | some .local => many
    | none => .undetermined⟩

theorem quota_scope (many : FactStatus) :
    quota.expected (some .national) many = .established ∧
    quota.expected (some .local) many = many ∧ quota.expected none many = .undetermined :=
  ⟨rfl, rfl, rfl⟩

/-- 适用主体按本法核定，任一路径成立即可。 -/
@[legal_model] structure Person where
  returnedStatus : FactStatus
  familyStatus : FactStatus

@[legal_model] def protectedPerson : LegalModel (Person → FactStatus) :=
  ⟨{ source := returned.reading.source.atPosition 7 "1" "归侨、侨眷有权依法申请成立社会团体"
     supporting := [⟨returned.reading.source, .relatedProvision, "归侨定义。"⟩,
       ⟨family.reading.source, .relatedProvision, "侨眷定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "任一身份足以满足两类人并列的主体条件。"
     scopeNote := "只判断主体，后续按各条另核行为。" },
   fun p => p.returnedStatus.or p.familyStatus⟩

/-- 未确认适用主体时不作个案结论。 -/
@[legal_model] def withinScope (p : Person) (condition : FactStatus) : FactStatus :=
  if protectedPerson.expected p = .established then condition else .undetermined

private theorem scope_iff (p : Person) (x : FactStatus) :
    withinScope p x = .established ↔
      (p.returnedStatus = .established ∨ p.familyStatus = .established) ∧ x = .established := by
  unfold withinScope
  rw [← either]
  change (if protectedPerson.expected p = _ then _ else _) = _ ↔
    protectedPerson.expected p = .established ∧ _
  split <;> simp_all

@[legal_model] def groups : LegalModel (List OrgType) :=
  ⟨{ source := returned.reading.source.atPosition 7 "2"
        "归侨、侨眷依法成立的社会团体的财产受法律保护，任何组织或者个人不得侵犯。"
     methods := [.literal]
     conclusion := "团体须已依法成立，保护对象为该团体财产。"
     scopeNote := "不从申请推定成立。" }, [Constitution.IndependentPowers.socialGroupType]⟩

@[legal_model] def groupTerms : LegalModel.EnumerationMapping groups where
  entries := [("社会团体", [Constitution.IndependentPowers.socialGroupType])]

@[legal_model, legal_organization_use] def groupRefs : OrganizationReferences groupTerms :=
  ⟨fun t => some (.organizationType t)⟩

@[legal_model] def association : LegalModel (Person → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus) :=
  ⟨{ groups.reading with
     supporting := [⟨protectedPerson.reading.source, .relatedProvision, "第1款的申请权独立于成立。"⟩]
     externalFacts := ["申请是否依法、该人是否已依法成立社会团体、财产是否归该团体。"] },
   fun p lawfulApplication formed owns =>
     (withinScope p lawfulApplication, withinScope p (formed.and owns))⟩

theorem association_property_iff (p : Person) (a f o : FactStatus) :
    (association.expected p a f o).2 = .established ↔
      (p.returnedStatus = .established ∨ p.familyStatus = .established) ∧
      f = .established ∧ o = .established := by
  simp only [association, scope_iff, FactStatus.and_eq_established_iff]

example : association.expected ⟨.negated, .established⟩ .established .undetermined .established =
    (.established, .undetermined) := by decide

/-- 第11条的支持义务覆盖一般产业。高新技术企业另标为重点。 -/
@[legal_model] def investment : LegalModel (Person → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus) :=
  ⟨{ source := returned.reading.source.atPosition 11 "1"
        "国家鼓励和引导归侨、侨眷依法投资兴办产业，特别是兴办高新技术企业，各级人民政府应当给予支持，其合法权益受法律保护。"
     methods := [.literal]
     conclusion := "各级人民政府的支持义务不以高新技术为必要条件，特别强调的对象须另具该性质。"
     scopeNote := "不确定具体支持方式或数额。"
     externalFacts := ["投资兴办产业、投资合法性、是否属于其中的高新技术企业项目。"] },
   fun p industry lawful highTech =>
     (withinScope p (industry.and lawful), withinScope p ((industry.and lawful).and highTech))⟩

theorem ordinary_industry (p : Person) (i l : FactStatus) (h : protectedPerson.expected p = .established) :
    investment.expected p i l .negated = (i.and l, .negated) := by
  cases e : i.and l <;> simp only [investment, withinScope, h, ite_true, e] <;> rfl

@[legal_model] def governments : LegalModel (List OrgRef) :=
  ⟨{ investment.reading with
     source := investment.reading.source.atPosition 11 "1" "各级人民政府应当给予支持"
     conclusion := "各级人民政府涵盖中央人民政府和地方各级人民政府。"
     scopeNote := "只列支持主体，不指定个案承办机关。" },
   [.organization OrganizationAuthority.stateCouncilOrgId,
    .organizationType Constitution.LocalOrgans.localGovernmentType]⟩

@[legal_model] def governmentTerms : LegalModel.EnumerationMapping governments where
  entries := [("各级人民政府", [.organization OrganizationAuthority.stateCouncilOrgId,
    .organizationType Constitution.LocalOrgans.localGovernmentType])]

@[legal_model, legal_organization_use] def governmentRefs : OrganizationReferences governmentTerms :=
  ⟨some⟩

/-- 房屋处置行为。共享动作只表示采取措施，具体种类由本条保留。 -/
@[legal_model, legal_action] inductive Measure where
  | expropriation | requisition | demolition
  deriving DecidableEq

@[legal_model] def measures : LegalModel (List Measure) :=
  ⟨{ source := returned.reading.source.atPosition 13 "2"
        "依法征收、征用、拆迁归侨、侨眷私有房屋的，建设单位应当按照国家有关规定给予合理补偿和妥善安置。"
     methods := [.literal]
     conclusion := "依法实施任一措施，建设单位须依国家有关规定兼顾合理补偿与妥善安置。"
     scopeNote := "只核对本款明示义务，不分配其他规范下的责任。" },
   [.expropriation, .requisition, .demolition]⟩

@[legal_model] def measureTerms : LegalModel.EnumerationMapping measures where
  entries := [("征收", [.expropriation]), ("征用", [.requisition]), ("拆迁", [.demolition])]

@[legal_model] def measureActions : LegalModel (Measure → List Shared.ActionVocabulary.Action) :=
  ⟨measures.reading, fun _ => [.takeMeasure]⟩

/-- 第1款明确国内要件，第2款单独保留原文明示的私有房屋要件。 -/
@[legal_model] def ownership : LegalModel (Person → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := returned.reading.source.atPosition 13 "1" "国家依法保护归侨、侨眷在国内私有房屋的所有权。"
     methods := [.literal]
     conclusion := "核对本人私有房屋及国内地点。"
     scopeNote := "不裁判权属争议。" },
   fun p privateHouse domestic => withinScope p (privateHouse.and domestic)⟩

/-- 同一行为的合法措施与非法侵占认定同时为真时，两条路径都留待复核。 -/
@[legal_model] structure Housing where
  privateHouse : FactStatus
  domestic : FactStatus
  lawful : Measure → FactStatus
  illegalOccupation : FactStatus
  causedLoss : FactStatus

@[legal_model] def lawfulMeasure (x : Housing) : FactStatus :=
  measures.expected.foldr (fun m acc => (x.lawful m).or acc) .negated

/-- 前项为建设单位两项义务的触发，后项为两项均履行。 -/
@[legal_model] def relocation :
    LegalModel (Person → Housing → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ measures.reading with
     externalFacts := ["房屋权属、每一措施是否依法实施、同一行为是否非法侵占、合理补偿和妥善安置的履行。"] },
   fun p x paid housed =>
     if lawfulMeasure x = .established ∧ x.illegalOccupation = .established then
       (.undetermined, .undetermined)
     else
       let duty := withinScope p (x.privateHouse.and (lawfulMeasure x))
       (duty, duty.and (paid.and housed))⟩

@[legal_model] def restitution : LegalModel (Person → Housing → FactStatus × FactStatus) :=
  ⟨{ source := returned.reading.source.atPosition 27 "1"
        "违反本法第十三条规定，非法侵占归侨、侨眷在国内私有房屋的，有关主管部门应当责令退还；造成损失的，依法承担赔偿责任。"
     supporting := [⟨ownership.reading.source, .relatedProvision, "核对所保护的国内私有房屋。"⟩,
       ⟨measures.reading.source, .relatedProvision, "区分对同一行为的相反认定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "非法侵占触发主管部门责令退还，侵占人赔偿另须造成损失。"
     scopeNote := "同一行为认定相抵触时不确定责任，不处理前后不同事件。"
     externalFacts := ["违反第13条的非法侵占及其所致损失。"] },
   fun p x =>
     if lawfulMeasure x = .established ∧ x.illegalOccupation = .established then
       (.undetermined, .undetermined)
     else
       let order := withinScope p ((ownership.expected p x.privateHouse x.domestic).and x.illegalOccupation)
       (order, order.and x.causedLoss)⟩

theorem relocation_iff (p : Person) (x : Housing) (paid housed : FactStatus) :
    (relocation.expected p x paid housed).2 = .established ↔
      x.illegalOccupation ≠ .established ∧
      (p.returnedStatus = .established ∨ p.familyStatus = .established) ∧
      x.privateHouse = .established ∧
      (x.lawful .expropriation = .established ∨ x.lawful .requisition = .established ∨
       x.lawful .demolition = .established) ∧ paid = .established ∧ housed = .established := by
  simp only [relocation, lawfulMeasure, measures, List.foldr_cons, List.foldr_nil, either]
  split <;> simp only [scope_iff, FactStatus.and_eq_established_iff, either] <;> grind

theorem return_and_loss (p : Person) (x : Housing)
    (h : protectedPerson.expected p = .established) (hp : x.privateHouse = .established)
    (hd : x.domestic = .established) (hi : x.illegalOccupation = .established)
    (hl : lawfulMeasure x ≠ .established) :
    restitution.expected p x = (.established, x.causedLoss) := by
  simp [restitution, ownership, hl, withinScope, h, hp, hd, hi, FactStatus.established_and]

theorem inconsistent_housing (p : Person) (x : Housing) (a b : FactStatus)
    (hl : lawfulMeasure x = .established) (hi : x.illegalOccupation = .established) :
    relocation.expected p x a b = (.undetermined, .undetermined) ∧
    restitution.expected p x = (.undetermined, .undetermined) := by
  simp [relocation, restitution, hl, hi]

example : relocation.expected ⟨.established, .negated⟩
    ⟨.established, .established, fun m => if m = .requisition then .established else .negated,
      .negated, .undetermined⟩ .established .negated = (.established, .negated) := by decide

/-- 只取实施办法第18条的延迟支付情形，不能从未延迟推出不存在其他侵害。 -/
@[legal_model] def remittance : LegalModel (Person → FactStatus → FactStatus →
    FactStatus × FactStatus) :=
  ⟨{ source := returned.reading.source.atPosition 15 "1" "国家保护归侨、侨眷的侨汇收入。"
     supporting := [⟨⟨⟨.pending "state_council_410" "中华人民共和国归侨侨眷权益保护法实施办法",
       "2004-07-01", 18, "1"⟩,
       "侨汇是归侨、侨眷的合法收入，其所有权受法律保护，任何组织或者个人不得侵占、延迟支付、强行借贷或者非法冻结、没收。"⟩,
       .companionNorm, "仅据此进一步检验延迟支付禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "侨汇收入受保护，另核同一笔是否发生被禁止的延迟支付。"
     scopeNote := "不自行设定延迟天数或判断其他支付争议。"
     externalFacts := ["该笔属于本人侨汇收入、延迟支付事实。"] },
   fun p income delayed => (withinScope p income, withinScope p (income.and delayed))⟩

theorem delay_iff (p : Person) (income delayed : FactStatus) :
    (remittance.expected p income delayed).2 = .established ↔
      (remittance.expected p income delayed).1 = .established ∧ delayed = .established := by
  simp only [remittance, scope_iff, FactStatus.and_eq_established_iff, and_assoc]

/-- 第18条第1款只触发限期办理义务，不推定许可或统一天数。 -/
@[legal_model] def processing : LegalModel (Person → FactStatus → FactStatus) :=
  ⟨{ source := returned.reading.source.atPosition 18 "1"
        "归侨、侨眷申请出境，有关主管部门应当在规定期限内办理手续。"
     methods := [.literal]
     conclusion := "申请即触发有关主管部门在规定期限内办理的义务。"
     scopeNote := "不判断期限届满或许可结果。"
     externalFacts := ["本人是否申请出境。"] }, withinScope⟩

@[legal_model, legal_non_action] inductive Reason where
  | critical | death | timedProperty
  deriving DecidableEq

@[legal_model] def reasons : LegalModel (List Reason) :=
  ⟨{ source := returned.reading.source.atPosition 18 "2"
        "归侨、侨眷确因境外直系亲属病危、死亡或者限期处理境外财产等特殊情况急需出境的，有关主管部门应当根据申请人提供的有效证明优先办理手续。"
     methods := [.literal]
     conclusion := "病危和死亡均指境外直系亲属，财产项有期限限定。"
     scopeNote := "仅列明示事由，等特殊情况另由外部核定。" },
   [.critical, .death, .timedProperty]⟩

@[legal_model] def reasonTerms : LegalModel.EnumerationMapping reasons where
  entries := [("境外直系亲属病危", [.critical]), ("死亡", [.death]),
              ("限期处理境外财产", [.timedProperty])]

/-- 急需须由本次申报的特殊情况引起。其他特殊情况包括未列明但经认可的情形。 -/
@[legal_model] structure ExitRequest where
  applied : FactStatus
  overseasDirectKin : FactStatus
  critical : FactStatus
  death : FactStatus
  overseasPropertyHandling : FactStatus
  timeLimit : FactStatus
  otherSpecial : FactStatus
  urgentBecause : FactStatus
  validProof : FactStatus

@[legal_model] def listed (x : ExitRequest) : FactStatus :=
  reasons.expected.foldr (fun r acc =>
    let hit := match r with
      | .critical => x.overseasDirectKin.and x.critical
      | .death => x.overseasDirectKin.and x.death
      | .timedProperty => x.overseasPropertyHandling.and x.timeLimit
    hit.or acc) .negated

@[legal_model] def priority : LegalModel (Person → ExitRequest → FactStatus) :=
  ⟨{ reasons.reading with
     supporting := [⟨processing.reading.source, .relatedProvision, "同一次申请的一般办理义务。"⟩]
     conclusion := "申请人确因明列或其他特殊情况急需出境且提供有效证明时优先办理。"
     externalFacts := ["境外直系亲属及其病危或死亡、境外财产处理及期限、其他特殊情况、急需因果与有效证明。"] },
   fun p x => withinScope p
     (((x.applied.and ((listed x).or x.otherSpecial)).and x.urgentBecause).and x.validProof)⟩

theorem priority_iff (p : Person) (x : ExitRequest) :
    priority.expected p x = .established ↔
      processing.expected p x.applied = .established ∧
      ((x.overseasDirectKin = .established ∧ x.critical = .established) ∨
       (x.overseasDirectKin = .established ∧ x.death = .established) ∨
       (x.overseasPropertyHandling = .established ∧ x.timeLimit = .established) ∨
       x.otherSpecial = .established) ∧
      x.urgentBecause = .established ∧ x.validProof = .established := by
  simp [priority, processing, scope_iff, listed, reasons, FactStatus.and_eq_established_iff,
    either, and_assoc, or_assoc]

/-- 仅比较财产事由的文字覆盖，不从实施办法推导无条件优先。 -/
@[legal_model] def propertyComparison :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := reasons.reading.source
     supporting := [⟨⟨⟨.pending "state_council_410" "中华人民共和国归侨侨眷权益保护法实施办法",
        "2004-07-01", 21, "2"⟩,
        "归侨、侨眷因境外直系亲属病危、死亡或者处理境外财产等特殊情况急需出境的，有关主管部门应当根据申请人提供的有效证明优先办理。"⟩,
        .companionNorm, "实施办法的财产项未写限期。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别核对法律和实施办法的财产项字面范围。"
     scopeNote := "两者都有等特殊情况，不据列举差别认定规范冲突。" },
   fun handling limit => (handling.and limit, handling)⟩

theorem property_boundary (other proof : FactStatus) :
    let p : Person := ⟨.negated, .established⟩
    let x : ExitRequest := ⟨.established, .negated, .negated, .negated, .established,
      .negated, other, .established, proof⟩
    propertyComparison.expected .established .negated = (.negated, .established) ∧
    processing.expected p x.applied = .established ∧
    priority.expected p x = other.and proof ∧
    priority.expected p { x with timeLimit := .established } = proof := by
  cases other <;> cases proof <;> decide

/-- 出境探亲权与本条第2款职工待遇分别输出。 -/
@[legal_model] def visit : LegalModel (Person → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus) :=
  ⟨{ source := returned.reading.source.atPosition 19 "2"
        "归侨、侨眷职工按照国家有关规定享受出境探亲的待遇。"
     supporting := [⟨returned.reading.source.atPosition 19 "1"
        "国家保障归侨、侨眷出境探亲的权利。", .relatedProvision, "第1款不以职工身份为限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "出境探亲权与职工依规定享受待遇的条件不同。"
     scopeNote := "不判断签证、假期天数和其他规范下的待遇。"
     externalFacts := ["出境探亲事项、职工身份及国家有关规定的待遇条件。"] },
   fun p purpose worker eligible =>
     (withinScope p purpose, withinScope p ((purpose.and worker).and eligible))⟩

theorem visit_benefits_iff (p : Person) (v w e : FactStatus) :
    (visit.expected p v w e).2 = .established ↔
      (visit.expected p v w e).1 = .established ∧ w = .established ∧ e = .established := by
  simp only [visit, scope_iff, FactStatus.and_eq_established_iff, and_assoc]

/-- 实施办法第23条第3款仅取一次性离职费路径，排除社保结算问题。 -/
@[legal_model] def departureFee : LegalModel (Person → FactStatus → FactStatus → FactStatus →
    FactStatus) :=
  ⟨{ source := ⟨⟨.pending "state_council_410" "中华人民共和国归侨侨眷权益保护法实施办法",
        "2004-07-01", 23, "3"⟩,
        "不符合国家规定退休条件的归侨、侨眷职工获准出境定居的，按照国家有关规定办理辞职、解聘、终止劳动关系手续，按照国家有关规定享受一次性离职费及相关待遇"⟩
     methods := [.literal]
     conclusion := "职工未达退休条件且获准出境定居时，适用依规定办理离职并享受一次性离职费的规定。"
     scopeNote := "仅判断适用范围，不判断实际给付、金额或保险关系终止。"
     externalFacts := ["职工身份、是否符合国家退休条件、获准出境定居。"] },
   fun p worker qualified approved => withinScope p ((worker.and qualified.not).and approved)⟩

theorem fee_iff (p : Person) (w q a : FactStatus) :
    departureFee.expected p w q a = .established ↔
      (p.returnedStatus = .established ∨ p.familyStatus = .established) ∧
      (w = .established ∧ q = .negated) ∧ a = .established := by
  cases q <;> simp [departureFee, scope_iff, FactStatus.and_eq_established_iff, FactStatus.not]

/-- 实施办法第24条第1款仅检查因申请出境停发工资这一种行为。 -/
@[legal_model] def wageStop : LegalModel (Person → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "state_council_410" "中华人民共和国归侨侨眷权益保护法实施办法",
        "2004-07-01", 24, "1"⟩,
        "归侨、侨眷在获得前往国家(地区)的入境签证前，所在工作单位或者学校不得因其申请出境而对其免职、辞退、解除劳动关系、停发工资或者责令退学"⟩
     methods := [.literal]
     conclusion := "取得目的地入境签证前，所在单位或学校因申请出境而停薪落入禁令。"
     scopeNote := "不处理保证金及其他行为，签证取得后不由本句推出许可。"
     externalFacts := ["是否为所在工作单位或学校、是否处于取得签证前、是否因申请出境停薪。"] },
   fun p actor before because =>
     if actor = .established then withinScope p (before.and because) else .undetermined⟩

theorem wage_stop_iff (p : Person) (actor before because : FactStatus) :
    wageStop.expected p actor before because = .established ↔
      actor = .established ∧ (p.returnedStatus = .established ∨ p.familyStatus = .established) ∧
      before = .established ∧ because = .established := by
  cases actor <;> simp [wageStop, scope_iff, FactStatus.and_eq_established_iff]

theorem outside_scope (p : Person) (x : ExitRequest) (v w e : FactStatus)
    (h : protectedPerson.expected p ≠ .established) :
    priority.expected p x = .undetermined ∧
    visit.expected p v w e = (.undetermined, .undetermined) ∧
    departureFee.expected p w e v = .undetermined ∧
    wageStop.expected p w e v = .undetermined := by
  simp [priority, visit, departureFee, wageStop, withinScope, h]

/- 法源回归同时检查法律与实施办法的条款位置，避免同号条文错接。 -/
example :
    [returned.reading.source, family.reading.source, kin.reading.source, congresses.reading.source,
     protectedPerson.reading.source, groups.reading.source, investment.reading.source,
     governments.reading.source, ownership.reading.source, measures.reading.source,
     remittance.reading.source, processing.reading.source, reasons.reading.source,
     visit.reading.supporting[0].source, visit.reading.source, restitution.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(2,"1"), (2,"2"), (2,"3"), (6,"1"), (7,"1"), (7,"2"), (11,"1"), (11,"1"),
     (13,"1"), (13,"2"), (15,"1"), (18,"1"), (18,"2"), (19,"1"), (19,"2"), (27,"1")] := by rfl

example :
    [remittance.reading.supporting[0].source, propertyComparison.reading.supporting[0].source,
     departureFee.reading.source, wageStop.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(18,"1"), (21,"2"), (23,"3"), (24,"1")] := by rfl

example :
    congressRefs.referent .national = some (.organization OrganizationAuthority.npcOrgId) ∧
    congressRefs.referent .local = some (.organizationType Constitution.LocalOrgans.localCongressType) ∧
    groupRefs.referent Constitution.IndependentPowers.socialGroupType =
      some (.organizationType Constitution.IndependentPowers.socialGroupType) := by decide

end CnLaw.Semantics.ReturnedOverseasChinese.Safeguards

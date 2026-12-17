import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.HistoricalCentralInstitutions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国国旗法》日常升挂、志哀和使用限制
2020-10-17 第二次修正，修正决定自 2021-01-01 施行。法源见 national-flag-display 双语映射。
第 5 条查每日依据，第 15–16 条分别查下半旗与覆盖，第 17–18 条查位置和操作，
第 19–20、23 条区分禁用与责任。按同一场所、逝者或行为取证，各项可并存。
三值中的否定只排除所问条件。未核定或证据矛盾的单项输入用未定。
-/
namespace CnLaw.Semantics.NationalFlag.Display
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "按清单合并三值证据，空表没有肯定证据"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) :=
  xs.foldr (fun x r => (f x).or r) FactStatus.negated

@[legal_auxiliary "三值析取的肯定条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值清单搜索的存在性刻画"]
private theorem found {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = _ ↔ _
    simp [either, ih]

/-! ## 每日升挂。口岸的出境入境属性不移用于哨所。 -/
@[legal_model, legal_non_action] inductive Landmark where
  | square | gate
  deriving DecidableEq

@[legal_model] def landmarks : LegalModel (List Landmark) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 5 "1.1"
        "北京天安门广场、新华门"
     methods := [.literal]
     conclusion := "两处各自成立。"
     scopeNote := "限第一项。" },
   [.square, .gate]⟩

@[legal_model] def landmarksTerms : LegalModel.EnumerationMapping landmarks where
  entries := [("北京天安门广场", [.square]),
              ("新华门", [.gate])]
@[legal_model, legal_non_action] inductive Institution where
  | party | standing | council | military | discipline | supervision | court | procuratorate
  deriving DecidableEq

@[legal_model] def central : LegalModel (List Institution) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 5 "1.2"
        "中国共产党中央委员会，全国人民代表大会常务委员会，国务院，中央军事委员会，中国共产党中央纪律检查委员会、国家监察委员会，最高人民法院，最高人民检察院"
     methods := [.literal]
     conclusion := "按各机关所在地独立核定。"
     scopeNote := "第二项至最高人民检察院。" },
   [.party, .standing, .council, .military, .discipline, .supervision, .court, .procuratorate]⟩

@[legal_model] def centralTerms : LegalModel.EnumerationMapping central where
  entries := [("中国共产党中央委员会", [.party]),
              ("全国人民代表大会常务委员会", [.standing]),
              ("国务院", [.council]),
              ("中央军事委员会", [.military]),
              ("中国共产党中央纪律检查委员会", [.discipline]),
              ("国家监察委员会", [.supervision]),
              ("最高人民法院", [.court]),
              ("最高人民检察院", [.procuratorate])]

@[legal_model, legal_organization_use] def centralRefs : OrganizationReferences centralTerms :=
  ⟨fun
    | .party => some (.organization Constitution.HistoricalCentralInstitutions.partyCentralCommittee)
    | .standing => some (.organization npcscOrgId)
    | .council => some (.organization stateCouncilOrgId)
    | .military => some (.organization centralMilitaryCommissionOrgId)
    | .supervision => some (.organization nationalSupervisionCommissionOrgId)
    | .court => some (.organization supremeCourtOrgId)
    | .procuratorate => some (.organization supremeProcuratorateOrgId)
    | .discipline => none⟩

@[legal_model, legal_non_action] inductive Port where
  | airport | harbor | rail | other
  deriving DecidableEq

@[legal_model] def ports : LegalModel (List Port) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 5 "1.4"
        "出境入境的机场、港口、火车站和其他边境口岸"
     methods := [.literal]
     conclusion := "出境入境属性限定口岸组，其他边境口岸仍可纳入。"
     scopeNote := "不含随后列出的哨所。" },
   [.airport, .harbor, .rail, .other]⟩

@[legal_model] def portsTerms : LegalModel.EnumerationMapping ports where
  entries := [("机场", [.airport]),
              ("港口", [.harbor]),
              ("火车站", [.rail]),
              ("其他边境口岸", [.other])]

@[legal_model] structure Site where
  landmark : Landmark → FactStatus
  institution : Institution → FactStatus
  nationalConsultative : FactStatus
  foreignMinistry : FactStatus
  port : Port → FactStatus
  entryExit : FactStatus
  borderOrCoastalPost : FactStatus

@[legal_model] def dailyBasis : LegalModel (Site → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 5 "1" "下列场所或者机构所在地，应当每日升挂国旗："
     methods := [.literal]
     supporting := [⟨landmarks.reading.source, .relatedProvision, "指定场所。"⟩,
       ⟨central.reading.source, .relatedProvision, "中央机构所在地。"⟩,
       ⟨central.reading.source.atPosition 5 "1.2" "中国人民政治协商会议全国委员会", .relatedProvision, "第二项续行。"⟩,
       ⟨central.reading.source.atPosition 5 "1.3" "外交部", .relatedProvision, "单列的部门。"⟩,
       ⟨ports.reading.source, .relatedProvision, "口岸组。"⟩,
       ⟨ports.reading.source.atPosition 5 "1.4" "边防海防哨所", .relatedProvision, "独立场所。"⟩]
     conclusion := "任一依据成立即有每日升挂的基础义务，无须另查工作日。"
     scopeNote := "不处理天气例外、时刻或其他条文的义务。"
     externalFacts := ["实际场所、机构所在地和出境入境属性。"] },
   fun s => (anyOf landmarks.expected s.landmark).or
     ((anyOf central.expected s.institution).or (s.nationalConsultative.or
       (s.foreignMinistry.or (s.borderOrCoastalPost.or
         (s.entryExit.and (anyOf ports.expected s.port))))))⟩

theorem daily_grounds (s : Site) :
    dailyBasis.expected s = .established ↔
      (∃ x ∈ landmarks.expected, s.landmark x = .established) ∨
      (∃ x ∈ central.expected, s.institution x = .established) ∨
      s.nationalConsultative = .established ∨ s.foreignMinistry = .established ∨
      s.borderOrCoastalPost = .established ∨ s.entryExit = .established ∧
        ∃ x ∈ ports.expected, s.port x = .established := by
  simp only [dailyBasis, either, found, FactStatus.and_eq_established_iff]

theorem airport_or_post (entry post : FactStatus) :
    dailyBasis.expected ⟨fun _ => .negated, fun _ => .negated, .negated, .negated,
      fun x => if x = .airport then .established else .negated, entry, post⟩ =
      post.or entry := by cases entry <;> cases post <;> decide

/-! ## 志哀依据、报请决定和日期场所分别判断。 -/
@[legal_model, legal_non_action] inductive Office where
  | president | chair | premier | militaryChair
  deriving DecidableEq

@[legal_model] def offices : LegalModel (List Office) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 15 "1.1"
        "中华人民共和国主席、全国人民代表大会常务委员会委员长、国务院总理、中央军事委员会主席"
     methods := [.literal]
     conclusion := "按职务核对逝者身份。"
     scopeNote := "第一项，不从机关身份推定任职。" },
   [.president, .chair, .premier, .militaryChair]⟩

@[legal_model] def officesTerms : LegalModel.EnumerationMapping offices where
  entries := [("中华人民共和国主席", [.president]),
              ("全国人民代表大会常务委员会委员长", [.chair]),
              ("国务院总理", [.premier]),
              ("中央军事委员会主席", [.militaryChair])]

@[legal_model, legal_organization_use] def officesRefs : OrganizationReferences officesTerms :=
  ⟨fun
    | .president => some (.organization presidencyOrgId)
    | _ => none⟩

@[legal_model] structure Person where
  deceased : FactStatus
  office : Office → FactStatus
  consultativeChair : FactStatus
  contributionChina : FactStatus
  contributionPeace : FactStatus
  contributionProgress : FactStatus

/-- 首项输出第一、二项，次项输出第三、四项。同一人士可有多个依据。 -/
@[legal_model] def mourning : LegalModel (Person → FactStatus × FactStatus) :=
  ⟨{ source := offices.reading.source.atPosition 15 "1" "下列人士逝世，下半旗志哀："
     methods := [.literal, .systematic]
     supporting := [⟨offices.reading.source, .relatedProvision, "第一项职务。"⟩,
       ⟨offices.reading.source.atPosition 15 "1.2" "中国人民政治协商会议全国委员会主席", .relatedProvision, "第二项。"⟩,
       ⟨offices.reading.source.atPosition 15 "1.3" "对中华人民共和国作出杰出贡献的人", .relatedProvision, "第三项。"⟩,
       ⟨offices.reading.source.atPosition 15 "1.4" "对世界和平或者人类进步事业作出杰出贡献的人", .relatedProvision, "第四项。"⟩]
     conclusion := "逝世为共同条件，按第三款涉及的项别分组。"
     scopeNote := "只查依据，不表示已作决定。"
     externalFacts := ["逝世、所任职务与各方面杰出贡献分别核定。"] },
   fun p => (p.deceased.and ((anyOf offices.expected p.office).or p.consultativeChair),
     p.deceased.and (p.contributionChina.or (p.contributionPeace.or p.contributionProgress)))⟩

theorem mourning_grounds (p : Person) :
    ((mourning.expected p).1 = .established ↔ p.deceased = .established ∧
      ((∃ x ∈ offices.expected, p.office x = .established) ∨ p.consultativeChair = .established)) ∧
    ((mourning.expected p).2 = .established ↔ p.deceased = .established ∧
      (p.contributionChina = .established ∨ p.contributionPeace = .established ∨
       p.contributionProgress = .established)) := by
  simp only [mourning, FactStatus.and_eq_established_iff, either, found, and_self]

@[legal_model, legal_non_action] inductive Incident where
  | disaster | health | other
  deriving DecidableEq

@[legal_model] def incidents : LegalModel (List Incident) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 15 "2"
        "严重自然灾害、突发公共卫生事件以及其他不幸事件"
     methods := [.literal]
     conclusion := "保留其他不幸事件。"
     scopeNote := "一次只查同一事件。" },
   [.disaster, .health, .other]⟩

@[legal_model] def incidentsTerms : LegalModel.EnumerationMapping incidents where
  entries := [("严重自然灾害", [.disaster]),
              ("突发公共卫生事件", [.health]),
              ("其他不幸事件", [.other])]

@[legal_model] def occasion : LegalModel (FactStatus → (Incident → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := incidents.reading.source.atPosition 15 "2"
       "举行国家公祭仪式或者发生严重自然灾害、突发公共卫生事件以及其他不幸事件造成特别重大伤亡的，可以在全国范围内下半旗志哀，也可以在部分地区或者特定场所下半旗志哀。"
     methods := [.literal]
     conclusion := "国家公祭独立成立，事件组须由该事件造成特别重大伤亡。"
     scopeNote := "只查可下半旗的事由，不选定范围。"
     externalFacts := ["公祭、事件性质及所致伤亡程度。"] },
   fun memorial event casualties => memorial.or ((anyOf incidents.expected event).and casualties)⟩

theorem memorial_or_casualties (m c : FactStatus) (e : Incident → FactStatus) :
    occasion.expected m e c = .established ↔ m = .established ∨
      (∃ x ∈ incidents.expected, e x = .established) ∧ c = .established := by
  simp only [occasion, either, FactStatus.and_eq_established_iff, found]

@[legal_model, legal_non_action] inductive Reporter where
  | department | provincial
  deriving DecidableEq

@[legal_model] def reporters : LegalModel (List Reporter) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 15 "3"
        "国务院有关部门或者省、自治区、直辖市人民政府"
     methods := [.literal]
     conclusion := "省级三类人民政府共用同一报请地位。"
     scopeNote := "部门须为有关部门。" },
   [.department, .provincial]⟩

@[legal_model] def reportersTerms : LegalModel.EnumerationMapping reporters where
  entries := [("国务院有关部门", [.department]),
              ("省、自治区、直辖市人民政府", [.provincial])]

@[legal_model, legal_organization_use] def reportersRefs : OrganizationReferences reportersTerms :=
  ⟨fun
    | .provincial => some (.organizationType Constitution.LocalOrgans.localGovernmentType)
    | .department => some (.organizationType Constitution.StateCouncil.councilDepartmentType)⟩

@[legal_model] def decisionMaker : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 15 "3"
        "报国务院决定"
     methods := [.literal]
     conclusion := "报请的决定机关为国务院。"
     scopeNote := "限第三款报请事项。" },
   [stateCouncilOrgId]⟩

@[legal_model] def decisionMakerTerms : LegalModel.EnumerationMapping decisionMaker where
  entries := [("国务院", [stateCouncilOrgId])]

@[legal_model, legal_organization_use] def decisionMakerRefs : OrganizationReferences decisionMakerTerms :=
  ⟨fun id => some (.organization id)⟩

@[legal_model] structure Procedure where
  reported : Reporter → FactStatus
  /-- 就同一事由作出肯定决定，先报后决的次序另核。 -/
  approved : OrgId → FactStatus
  /-- 仅比较文书先后，报请者资格和决定内容不由此推定。 -/
  inOrder : FactStatus

@[legal_model] def approval : LegalModel (FactStatus → FactStatus → Procedure → FactStatus) :=
  ⟨{ source := reporters.reading.source.atPosition 15 "3"
       "依照本条第一款第三项、第四项和第二款的规定下半旗，由国务院有关部门或者省、自治区、直辖市人民政府报国务院决定。"
     methods := [.literal, .systematic]
     supporting := [⟨mourning.reading.source, .relatedProvision, "贡献事由取第二个输出。"⟩,
       ⟨occasion.reading.source, .relatedProvision, "公祭或事件事由。"⟩]
     conclusion := "所列事由须核报请主体、国务院肯定决定与报决次序。"
     scopeNote := "只问第三款路径是否具备，不排除第一、二项独立依据。"
     externalFacts := ["所依贡献或公祭事件事由、实际报请与决定记录。"] },
   fun contribution event r => (contribution.or event).and
     ((anyOf reporters.expected r.reported).and
       ((anyOf decisionMaker.expected r.approved).and r.inOrder))⟩

theorem approval_iff (c e : FactStatus) (r : Procedure) :
    approval.expected c e r = .established ↔
      (c = .established ∨ e = .established) ∧
      (r.reported .department = .established ∨ r.reported .provincial = .established) ∧
      r.approved stateCouncilOrgId = .established ∧ r.inOrder = .established := by
  simp [approval, reporters, decisionMaker, FactStatus.and_eq_established_iff, either, found]

@[legal_model] def schedule : LegalModel (FactStatus → (OrgId → FactStatus) → FactStatus) :=
  ⟨{ source := reporters.reading.source.atPosition 15 "4"
       "依照本条规定下半旗的日期和场所，由国家成立的治丧机构或者国务院决定。"
     methods := [.literal]
     conclusion := "两类决定主体择一即可，每一输入均指决定了日期和场所。"
     scopeNote := "不代替第三款决定，分由不同主体决定两事项的证据留待核定。" },
   fun funeralBody decided => funeralBody.or (decided stateCouncilOrgId)⟩

theorem schedule_without_approval (r : Procedure) (h : r.approved stateCouncilOrgId = .negated)
    (d : OrgId → FactStatus) (c e : FactStatus) :
    schedule.expected .established d = .established ∧ approval.expected c e r = .negated := by
  change _ ∧ (c.or e).and ((anyOf reporters.expected r.reported).and
    (((r.approved stateCouncilOrgId).or .negated).and r.inOrder)) = _
  rw [h]
  cases c.or e <;> cases anyOf reporters.expected r.reported <;> exact ⟨rfl, rfl⟩

/-! ## 覆盖许可不沿用全部下半旗事由。 -/
@[legal_model, legal_non_action] inductive ObjectKind where
  | body | coffin | urn
  deriving DecidableEq

@[legal_model] def objects : LegalModel (List ObjectKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 16 "1"
        "遗体、灵柩或者骨灰盒"
     methods := [.literal]
     conclusion := "只查逝者本人的三种对象。"
     scopeNote := "不含其他物品。" },
   [.body, .coffin, .urn]⟩

@[legal_model] def objectsTerms : LegalModel.EnumerationMapping objects where
  entries := [("遗体", [.body]),
              ("灵柩", [.coffin]),
              ("骨灰盒", [.urn])]

@[legal_model] structure Ceremony where
  person : Person
  martyr : FactStatus
  designatedOther : FactStatus
  memorial : FactStatus
  target : ObjectKind → FactStatus

@[legal_model] def covering : LegalModel (Ceremony → FactStatus) :=
  ⟨{ source := objects.reading.source.atPosition 16 "1"
       "下列人士逝世，举行哀悼仪式时，其遗体、灵柩或者骨灰盒可以覆盖国旗："
     methods := [.literal, .systematic]
     supporting := [⟨objects.reading.source.atPosition 16 "1.1" "本法第十五条第一款第一项至第三项规定的人士", .relatedProvision, "转致止于第三项。"⟩,
       ⟨objects.reading.source.atPosition 16 "1.2" "烈士", .relatedProvision, "独立资格。"⟩,
       ⟨objects.reading.source.atPosition 16 "1.3" "国家规定的其他人士", .relatedProvision, "须有国家规定。"⟩,
       ⟨mourning.reading.source, .relatedProvision, "复用职务组，贡献只取对中国的贡献。"⟩]
     conclusion := "资格、逝世、哀悼仪式和覆盖对象须同时符合，不要求已有下半旗决定。"
     scopeNote := "只查本款许可条件，另查使用禁令。"
     externalFacts := ["烈士、国家另定资格、仪式和对象归属。"] },
   fun c => c.memorial.and ((anyOf objects.expected c.target).and
     ((mourning.expected c.person).1.or (c.person.deceased.and
       (c.person.contributionChina.or (c.martyr.or c.designatedOther)))))⟩

theorem covering_iff (c : Ceremony) :
    covering.expected c = .established ↔ c.memorial = .established ∧
      (∃ x ∈ objects.expected, c.target x = .established) ∧ c.person.deceased = .established ∧
      ((∃ x ∈ offices.expected, c.person.office x = .established) ∨
       c.person.consultativeChair = .established ∨ c.person.contributionChina = .established ∨
       c.martyr = .established ∨ c.designatedOther = .established) := by
  simp only [covering, either, FactStatus.and_eq_established_iff, found, (mourning_grounds c.person).1,
    ← and_or_left, or_assoc]

/-- 即使有第四项贡献，也须另查烈士等独立资格。 -/
theorem fourth_item (martyr other : FactStatus) :
    let p : Person := ⟨.established, fun _ => .negated, .negated, .negated, .established, .negated⟩
    (mourning.expected p).2 = .established ∧
    covering.expected ⟨p, martyr, other, .established,
      fun x => if x = .urn then .established else .negated⟩ = martyr.or other := by
  cases martyr <;> cases other <;> decide

/-! ## 与其他旗帜同时升挂与下半旗操作。 -/
@[legal_model, legal_non_action] inductive Position where
  | central | higher | prominent
  deriving DecidableEq

@[legal_model] def positions : LegalModel (List Position) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 17 "3"
        "中心、较高或者突出的位置"
     methods := [.literal]
     conclusion := "三种位置择一。"
     scopeNote := "限同时升挂。" },
   [.central, .higher, .prominent]⟩

@[legal_model] def positionsTerms : LegalModel.EnumerationMapping positions where
  entries := [("中心", [.central]),
              ("较高", [.higher]),
              ("突出", [.prominent])]

@[legal_model] def placement : LegalModel (FactStatus → (Position → FactStatus) → FactStatus) :=
  ⟨{ source := positions.reading.source.atPosition 17 "3"
       "国旗与其他旗帜同时升挂时，应当将国旗置于中心、较高或者突出的位置。"
     methods := [.literal]
     conclusion := "同时升挂已确认时才评价位置是否符合本款。"
     scopeNote := "不裁断外事活动特别要求或列队次序。" },
   fun simultaneous atPlace => match simultaneous with
     | .established => anyOf positions.expected atPlace
     | _ => .undetermined⟩

theorem placement_iff (s : FactStatus) (f : Position → FactStatus) :
    placement.expected s f = .established ↔ s = .established ∧
      (f .central = .established ∨ f .higher = .established ∨ f .prominent = .established) := by
  cases s <;> simp [placement, positions, found]

/-- 一组同单位整数读数（杆长、旗顶距杆顶距离）。缺测、零杆长、超长不作有效测量。 -/
@[legal_model] def third : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := positions.reading.source.atPosition 18 "2" "旗顶与杆顶之间的距离为旗杆全长的三分之一处"
     methods := [.literal]
     conclusion := "按精确等式检验，无取整容差。"
     assumptions := ["读数可换算到同一细分单位，要求正杆长且距离不大于杆长。"]
     scopeNote := "只查停留位置，不从位置推断程序。" },
   fun reading => match reading with
     | none => .undetermined
     | some (length, gap) =>
       if length = 0 ∨ gap > length then .undetermined
       else .ofBool (decide (3 * gap = length))⟩

@[legal_model] def sequenceCheck :
    LegalModel (FactStatus → Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := third.reading.source.atPosition 18 "2"
       "下半旗时，应当先将国旗升至杆顶，然后降至旗顶与杆顶之间的距离为旗杆全长的三分之一处；降下时，应当先将国旗升至杆顶，然后再降下。"
     methods := [.literal]
     conclusion := "完整操作中两次降旗之前都须先到杆顶。"
     scopeNote := "限已结束的下半旗全过程。"
     externalFacts := ["首次先到顶再下调、停留位置读数、最终先回顶再降下。"] },
   fun first reading last => first.and ((third.expected reading).and last)⟩

theorem sequence_iff (a b : FactStatus) (l g : Nat) :
    sequenceCheck.expected a (some (l,g)) b = .established ↔
      a = .established ∧ 0 < l ∧ 3 * g = l ∧ b = .established := by
  simp only [sequenceCheck, FactStatus.and_eq_established_iff, third]
  split <;> simp [FactStatus.ofBool] <;> grind

theorem invalid_measurement (l g : Nat) :
    third.expected (some (l,g)) = .undetermined ↔ l = 0 ∨ g > l := by
  simp only [third]
  split <;> rename_i h
  · exact iff_of_true rfl h
  · cases decide (3*g = l) <;> simp [FactStatus.ofBool, h]

theorem missing_measurement (a b : FactStatus) :
    sequenceCheck.expected a none b =
      if a = .negated ∨ b = .negated then .negated else .undetermined := by
  cases a <;> cases b <;> decide

theorem third_neighbors (k : Nat) (h : 0 < k) :
    third.expected (some (3*k,k-1)) = .negated ∧
    third.expected (some (3*k,k)) = .established ∧
    third.expected (some (3*k,k+1)) = .negated := by
  simp [third, show 3*k ≠ 0 by omega, show ¬ k-1 > 3*k by omega, show ¬ k > 3*k by omega,
    show ¬ k+1 > 3*k by omega, show 3*(k-1) ≠ 3*k by omega, show 3*(k+1) ≠ 3*k by omega, FactStatus.ofBool]

example : sequenceCheck.expected .established (some (9,3)) .negated = .negated ∧
    sequenceCheck.expected .established (some (9,3)) .established = .established := by decide

/-! ## 禁用条件与责任依据分开。 -/
@[legal_model, legal_non_action] inductive Defect where
  | damaged | soiled | faded | nonstandard
  deriving DecidableEq

@[legal_model] def defects : LegalModel (List Defect) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 19 "1"
        "破损、污损、褪色或者不合规格的国旗"
     methods := [.literal]
     conclusion := "任一状态足够。"
     scopeNote := "限实物国旗。" },
   [.damaged, .soiled, .faded, .nonstandard]⟩

@[legal_model] def defectsTerms : LegalModel.EnumerationMapping defects where
  entries := [("破损", [.damaged]),
              ("污损", [.soiled]),
              ("褪色", [.faded]),
              ("不合规格", [.nonstandard])]

@[legal_model] def forbiddenFlag :
    LegalModel ((Defect → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := defects.reading.source.atPosition 19 "1"
       "不得升挂或者使用破损、污损、褪色或者不合规格的国旗，不得倒挂、倒插或者以其他有损国旗尊严的方式升挂、使用国旗。"
     methods := [.literal]
     conclusion := "旗面等状态与使用方式独立触发禁令。"
     scopeNote := "给定拟升挂或使用的实物国旗，判断该方案是否被禁止。"
     externalFacts := ["国旗状态、倒挂、倒插、其他有损尊严方式。"] },
   fun f inverted reversed other => (anyOf defects.expected f).or (inverted.or (reversed.or other))⟩

theorem flag_ban_iff (f : Defect → FactStatus) (i r o : FactStatus) :
    forbiddenFlag.expected f i r o = .established ↔
      (f .damaged = .established ∨ f .soiled = .established ∨
       f .faded = .established ∨ f .nonstandard = .established) ∨
      i = .established ∨ r = .established ∨ o = .established := by
  simp [forbiddenFlag, defects, either, found]

@[legal_model, legal_non_action] inductive Purpose where
  | trademark | patentedDesign | commercialAd
  deriving DecidableEq

@[legal_model] def purposes : LegalModel (List Purpose) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 20 "1"
        "商标、授予专利权的外观设计和商业广告"
     methods := [.literal]
     conclusion := "三项分别禁止，广告以商业性为限。"
     scopeNote := "仅本句明列用途。" },
   [.trademark, .patentedDesign, .commercialAd]⟩

@[legal_model] def purposesTerms : LegalModel.EnumerationMapping purposes where
  entries := [("商标", [.trademark]),
              ("授予专利权的外观设计", [.patentedDesign]),
              ("商业广告", [.commercialAd])]

@[legal_model] def forbiddenUse :
    LegalModel ((Purpose → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := purposes.reading.source.atPosition 20 "1"
       "国旗及其图案不得用作商标、授予专利权的外观设计和商业广告，不得用于私人丧事活动等不适宜的情形。"
     methods := [.literal]
     conclusion := "实物与图案同受限制，私人丧事活动之外保留其他不适宜情形。"
     scopeNote := "给定国旗或其图案的用途，不判断其他标识。"
     externalFacts := ["用途、是否私人丧事、其他不适宜情形。"] },
   fun f privateFuneral other => (anyOf purposes.expected f).or (privateFuneral.or other)⟩

theorem use_ban_iff (f : Purpose → FactStatus) (p o : FactStatus) :
    forbiddenUse.expected f p o = .established ↔
      (f .trademark = .established ∨ f .patentedDesign = .established ∨
       f .commercialAd = .established) ∨ p = .established ∨ o = .established := by
  simp [forbiddenUse, purposes, either, found]

/-- 同一覆盖方案分别查许可条件和禁令。两者同时成立时不自动择一。 -/
@[legal_model] def funeralCheck : LegalModel (Ceremony → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := forbiddenUse.reading.source
     methods := [.systematic]
     supporting := [⟨covering.reading.source, .relatedProvision, "哀悼仪式中的覆盖许可。"⟩]
     conclusion := "只在许可条件成立且无本条所查丧事等禁因时肯定，两者同时成立留待复核。"
     scopeNote := "仅检验非商标、非专利外观设计、非商业广告的覆盖方案，不判国旗本身状态。" },
   fun c p o =>
     let permit := covering.expected c
     let ban := forbiddenUse.expected (fun _ => .negated) p o
     if permit = .established ∧ ban = .established then .undetermined
     else permit.and ban.not⟩

theorem funeral_overlap (c : Ceremony) (h : covering.expected c = .established) :
    funeralCheck.expected c .negated .negated = .established ∧
    funeralCheck.expected c .established .negated = .undetermined ∧
    funeralCheck.expected c .undetermined .negated = .undetermined := by
  simp only [funeralCheck, h]
  decide

example : covering.expected
    ⟨⟨.established, fun _ => .negated, .negated, .negated, .established, .negated⟩,
      .established, .negated, .established, fun x => if x = .body then .established else .negated⟩
    = .established := by decide

@[legal_model, legal_action] inductive Means where
  | burn | destroy | scribble | defile | trample
  deriving DecidableEq

@[legal_model] def means : LegalModel (List Means) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 23 "1"
        "焚烧、毁损、涂划、玷污、践踏"
     methods := [.literal]
     conclusion := "列举的是行为方式，尚须核侮辱性质。"
     scopeNote := "其他方式另核。" },
   [.burn, .destroy, .scribble, .defile, .trample]⟩

@[legal_model] def meansTerms : LegalModel.EnumerationMapping means where
  entries := [("焚烧", [.burn]),
              ("毁损", [.destroy]),
              ("涂划", [.scribble]),
              ("玷污", [.defile]),
              ("践踏", [.trample])]

@[legal_model] def meansActions : LegalModel (Means → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := means.reading.source
     methods := [.literal]
     conclusion := "共享词汇只表示实施行为，具体方式由本条区分。"
     scopeNote := "不据行为类型推定故意。" }, fun _ => [.conduct]⟩

@[legal_model] def detaining : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_02_018", "2021-01-01"⟩ 23 "1"
        "公安机关"
     methods := [.literal]
     conclusion := "拘留主体限定为公安机关。"
     scopeNote := "不判断个案管辖。" },
   [publicSecurityType]⟩

@[legal_model] def detainingTerms : LegalModel.EnumerationMapping detaining where
  entries := [("公安机关", [publicSecurityType])]

@[legal_model, legal_organization_use] def detainingRefs : OrganizationReferences detainingTerms :=
  ⟨fun t => some (.organizationType t)⟩

@[legal_model] structure Conduct where
  publicPlace : FactStatus
  intentional : FactStatus
  insultsNationalFlag : FactStatus
  specified : Means → FactStatus
  otherMeans : FactStatus

@[legal_model] def common : LegalModel (Conduct → FactStatus) :=
  ⟨{ source := means.reading.source.atPosition 23 "1"
       "在公共场合故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国旗的"
     methods := [.literal]
     conclusion := "公共场合、故意、侮辱国旗和相应方式须同时核实。"
     scopeNote := "其他方式另核，禁用国旗不当然满足这些条件。" },
   fun c => c.publicPlace.and (c.intentional.and (c.insultsNationalFlag.and
     ((anyOf means.expected c.specified).or c.otherMeans)))⟩

theorem common_iff (c : Conduct) :
    common.expected c = .established ↔ c.publicPlace = .established ∧
      c.intentional = .established ∧ c.insultsNationalFlag = .established ∧
      ((∃ x ∈ means.expected, c.specified x = .established) ∨ c.otherMeans = .established) := by
  simp only [common, FactStatus.and_eq_established_iff, either, found]

/-- 共同条件已核实时依次输出刑责转致、较轻分支。 -/
@[legal_model] def routes : LegalModel (Conduct → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := means.reading.source.atPosition 23 "1"
       "在公共场合故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国旗的，依法追究刑事责任；情节较轻的，由公安机关处以十五日以下拘留。"
     methods := [.literal]
     conclusion := "将较轻作为分流条件，非较轻转查刑责。"
     scopeNote := "不判有罪、免责或实际处罚。"
     externalFacts := ["情节是否较轻。"] },
   fun c light => match common.expected c with
     | .established => (light.not, light)
     | _ => (.undetermined, .undetermined)⟩

theorem route_split (c : Conduct) (h : common.expected c = .established) :
    routes.expected c .negated = (.established, .negated) ∧
    routes.expected c .established = (.negated, .established) ∧
    routes.expected c .undetermined = (.undetermined, .undetermined) := by
  simp [routes, h, FactStatus.not]

theorem faded_without_intent (c : Conduct) (h : c.intentional = .negated) (l : FactStatus) :
    forbiddenFlag.expected (fun x => if x = .faded then .established else .negated)
      .negated .negated .negated = .established ∧
    routes.expected c l = (.undetermined, .undetermined) := by
  constructor
  · decide
  · have hn : common.expected c ≠ .established := by simp [common_iff, h]
    cases he : common.expected c <;> first | contradiction | simp [routes, he]

@[legal_model] def detentionLimit : LegalModel (OrgType → Option Nat → FactStatus) :=
  ⟨{ source := means.reading.source.atPosition 23 "1" "情节较轻的，由公安机关处以十五日以下拘留。"
     methods := [.literal]
     conclusion := "以下含十五日，仅检验拟拘留日数上限。"
     assumptions := ["零日不构成可核的正日数方案。"]
     scopeNote := "限较轻分支，不设法定下限，不判断其他处罚条件。" },
   fun issuer days => match days with
     | none => .undetermined
     | some n => if issuer ∈ detaining.expected ∧ n ≠ 0 then .ofBool (decide (n ≤ 15))
                 else .undetermined⟩

theorem detention_iff (t : OrgType) (n : Nat) :
    detentionLimit.expected t (some n) = .established ↔
      t = publicSecurityType ∧ n ≠ 0 ∧ n ≤ 15 := by
  simp [detentionLimit, detaining, FactStatus.ofBool]
  split <;> simp_all <;> grind

theorem detention_missing (t : OrgType) (d : Option Nat) :
    detentionLimit.expected t d = .undetermined ↔
      t ≠ publicSecurityType ∨ d = none ∨ d = some 0 := by
  cases d with
  | none => simp [detentionLimit]
  | some n =>
    by_cases ht : t = publicSecurityType
    · subst t
      cases n with
      | zero => simp [detentionLimit, detaining]
      | succ k =>
        simp only [detentionLimit, detaining, List.mem_singleton, ne_eq,
          Nat.succ_ne_zero, not_false_eq_true, and_self, ite_true]
        cases decide (k.succ ≤ 15) <;> simp [FactStatus.ofBool]
    · simp [detentionLimit, detaining, ht]

theorem detention_edges (t : OrgType) :
    let result := fun d => detentionLimit.expected t (some d)
    (result 14, result 15, result 16) =
      if t = publicSecurityType then (.established, .established, .negated)
      else (.undetermined, .undetermined, .undetermined) := by
  by_cases h : t = publicSecurityType
  · subst t
    decide
  · simp [detentionLimit, detaining, h]

-- 同一报请程序改为决定内容未核、次序颠倒或由非国务院机关作出决定。
example :
    let report := fun x : Reporter => if x = .provincial then FactStatus.established else .negated
    let byCouncil := fun id : OrgId => if id = stateCouncilOrgId then FactStatus.established else .negated
    let check := approval.expected .negated .established
    check ⟨report, byCouncil, .established⟩ = .established ∧
    check ⟨report, fun _ => .undetermined, .established⟩ = .undetermined ∧
    check ⟨report, byCouncil, .negated⟩ = .negated ∧
    check ⟨report, fun id => if id = npcscOrgId then .established else .negated,
      .established⟩ = .negated := by decide

example :
    let event := fun i : Incident => if i = .health then FactStatus.established else .negated
    occasion.expected .negated event .undetermined = .undetermined ∧
    occasion.expected .negated event .negated = .negated ∧
    occasion.expected .established event .negated = .established ∧
    forbiddenUse.expected (fun x => if x = .commercialAd then .established else .negated)
      .negated .negated = .established ∧
    forbiddenUse.expected (fun _ => .negated) .negated .undetermined = .undetermined := by decide

-- 逐组核对条号与引据，避免计算未变却把依据移到相邻条。
example :
    [landmarks.reading, central.reading, ports.reading, dailyBasis.reading].all
      (fun r => r.source.provision.article == 5) = true ∧
    [offices.reading, mourning.reading, incidents.reading, occasion.reading,
     reporters.reading, decisionMaker.reading, approval.reading, schedule.reading].all
      (fun r => r.source.provision.article == 15) = true ∧
    [objects.reading, covering.reading, positions.reading, placement.reading,
     third.reading, sequenceCheck.reading, defects.reading, forbiddenFlag.reading,
     purposes.reading, forbiddenUse.reading, means.reading, detaining.reading, common.reading,
     routes.reading, detentionLimit.reading].map (fun r => r.source.provision.article) =
      [16,16,17,17,18,18,19,19,20,20,23,23,23,23,23] := by decide

example :
    dailyBasis.reading.supporting.map (fun s => s.source.provision.article) = [5,5,5,5,5,5] ∧
    mourning.reading.supporting.map (fun s => s.source.provision.article) = [15,15,15,15] ∧
    covering.reading.supporting.map (fun s => s.source.provision.article) = [16,16,16,15] := by decide

-- 确保机关引用在按词项查找时仍能返回已登记身份。
example :
    [.standing, .council, .military, .supervision, .court, .procuratorate].map centralRefs.referent =
      [npcscOrgId, stateCouncilOrgId, centralMilitaryCommissionOrgId, nationalSupervisionCommissionOrgId,
       supremeCourtOrgId, supremeProcuratorateOrgId].map (fun id => some (.organization id)) ∧
    officesRefs.referent .president = some (.organization presidencyOrgId) ∧
    reportersRefs.referent .provincial = some (.organizationType Constitution.LocalOrgans.localGovernmentType) ∧
    reportersRefs.referent .department = some (.organizationType Constitution.StateCouncil.councilDepartmentType) ∧
    decisionMakerRefs.referent stateCouncilOrgId = some (.organization stateCouncilOrgId) ∧
    detainingRefs.referent publicSecurityType = some (.organizationType publicSecurityType) := by decide

example : centralRefs.referent .party =
    some (.organization Constitution.HistoricalCentralInstitutions.partyCentralCommittee) := by decide

end CnLaw.Semantics.NationalFlag.Display

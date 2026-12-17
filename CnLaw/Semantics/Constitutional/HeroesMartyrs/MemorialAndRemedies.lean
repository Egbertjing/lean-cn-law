import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》纪念设施、教育与人格权益救济
2018-04-27 通过，2018-05-01 施行。第9、10、27条核开放与现场处置，
第17条核教育职责，第22、25、26条区分禁止、起诉和民事责任。
每次考察同一设施或同一英烈所涉同一行为。相互抵触的单项证据记未定。
否定仅指所问条件未满足。各法定机关的职责分别考察，不据此认定具体人员有权执法。
-/

namespace CnLaw.Semantics.HeroesMartyrs.MemorialAndRemedies
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取确证的逻辑等价式"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-! ## 开放与现场处置 -/

@[legal_model] def freeAccess : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 9 "1"
       "英雄烈士纪念设施应当免费向社会开放，供公众瞻仰、悼念英雄烈士，开展纪念教育活动，告慰先烈英灵。"
     methods := [.literal]
     conclusion := "向社会开放并且免费才符合首款一般标准。"
     scopeNote := "只核英雄烈士纪念设施的开放表现，军管情形另查第二款。"
     externalFacts := ["是否向社会开放、是否免费"] },
   fun publicAccess free => publicAccess.and free⟩

@[legal_model] def access : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 9 "2"
       "前款规定的纪念设施由军队有关单位管理的，按照军队有关规定实行开放。"
     methods := [.systematic]
     supporting := [⟨freeAccess.reading.source, .relatedProvision, "首款规定一般开放标准。"⟩]
     conclusion := "确认非军管时可直接核对一般标准，军管时还需查军队有关规定。"
     scopeNote := "只凭开放和收费事实不能判断军管设施是否合规，也不推出可以收费或关闭。"
     externalFacts := ["是否由军队有关单位管理、开放与免费情况"] },
   fun military opened free =>
     if military = .negated then freeAccess.expected opened free else .undetermined⟩

theorem access_iff (m o f : FactStatus) :
    access.expected m o f = .established ↔
      m = .negated ∧ o = .established ∧ f = .established := by
  cases m <;> simp [access, freeAccess, FactStatus.and_eq_established_iff]

theorem military_review (o f : FactStatus) :
    access.expected .established o f = .undetermined ∧
    access.expected .undetermined o f = .undetermined := by
  constructor <;> rfl

@[legal_model] def harmfulActivity : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 10 "2"
       "任何组织和个人不得在英雄烈士纪念设施保护范围内从事有损纪念英雄烈士环境和氛围的活动"
     methods := [.literal]
     conclusion := "对任何组织和个人，活动地点和损害纪念环境氛围缺一不可。"
     scopeNote := "只查活动禁令，不以是否听从劝阻为要件。"
     externalFacts := ["活动地点在保护范围内、活动有损纪念环境和氛围"] },
   fun inside harmful => inside.and harmful⟩

@[legal_model, legal_non_action] inductive Property where
  | land | facility
  deriving DecidableEq

@[legal_model] def propertyScope : LegalModel (List Property) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 10 "2"
       "土地和设施"
     methods := [.literal]
     conclusion := "土地与设施各自属于侵占禁令的对象。"
     scopeNote := "保护范围另核。" }, [.land, .facility]⟩

@[legal_model] def propertyTerms : LegalModel.EnumerationMapping propertyScope :=
  { entries := [("土地", [.land]), ("设施", [.facility])] }

/-- 分别核对侵占和对纪念设施本身的破坏、污损。 -/
@[legal_model] def propertyBan :
    LegalModel (Option Property → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 10 "2"
       "不得侵占英雄烈士纪念设施保护范围内的土地和设施，不得破坏、污损英雄烈士纪念设施。"
     methods := [.literal]
     conclusion := "侵占查对象是否在保护范围内。破坏或污损直接查对象是否为英烈纪念设施。"
     scopeNote := "按同一对象核查任一禁令是否命中。设施可含一般设施，土地指单独地块，若又标为纪念设施本身则待核。"
     externalFacts := ["对象类别（不明用 none）、是否为英烈纪念设施、对象位置、侵占、破坏、污损事实"] },
   fun obj memorial inside occupied damaged defaced =>
     let encroachment := inside.and occupied
     match obj with
     | none => .undetermined
     | some .land => if memorial = .established then .undetermined else encroachment
     | some .facility => encroachment.or (memorial.and (damaged.or defaced))⟩

theorem unclear_property (m i o d f : FactStatus) :
    propertyBan.expected none m i o d f = .undetermined ∧
    propertyBan.expected (some .land) .established i o d f = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem property_boundary (m i o d f : FactStatus) :
    propertyBan.expected (some .land) m i o d f = .established ↔
      m ≠ .established ∧ i = .established ∧ o = .established := by
  cases m <;> simp [propertyBan, FactStatus.and_eq_established_iff]

theorem facility_boundary (m i o d f : FactStatus) :
    propertyBan.expected (some .facility) m i o d f = .established ↔
      (i = .established ∧ o = .established) ∨
      m = .established ∧ (d = .established ∨ f = .established) := by
  simp only [propertyBan, either, FactStatus.and_eq_established_iff]

/-- 第一项为保护单位及时劝阻，第二项为法定主管部门依职责批评教育、责令改正。 -/
@[legal_model] def intervention :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 27 "1"
       "在英雄烈士纪念设施保护范围内从事有损纪念英雄烈士环境和氛围的活动的，纪念设施保护单位应当及时劝阻；不听劝阻的，由县级以上地方人民政府负责英雄烈士保护工作的部门、文物主管部门按照职责规定给予批评教育，责令改正"
     methods := [.literal, .systematic]
     supporting := [⟨harmfulActivity.reading.source, .relatedProvision, "复用同一地点及活动条件。"⟩]
     conclusion := "保护单位先劝阻。不听劝阻才触发县级以上地方政府英烈保护部门、文物主管部门依职责处理。"
     scopeNote := "不判断具体分工、及时性的天数或治安处罚。"
     externalFacts := ["地点与活动性质、经劝阻仍不听的事实（含实际劝阻）"] },
   fun inside harmful refused =>
     let duty := harmfulActivity.expected inside harmful
     (duty, duty.and refused)⟩

theorem intervention_iff (i h r : FactStatus) :
    ((intervention.expected i h r).1 = .established ↔ i = .established ∧ h = .established) ∧
    ((intervention.expected i h r).2 = .established ↔
      (i = .established ∧ h = .established) ∧ r = .established) := by
  simp only [intervention, harmfulActivity, FactStatus.and_eq_established_iff, iff_self, and_self]

theorem refusal_boundary (r : FactStatus) :
    intervention.expected .established .established r = (.established, r) := by
  cases r <;> rfl

@[legal_model, legal_non_action] inductive Authority where
  | protection | heritage
  deriving DecidableEq

@[legal_model] def authorities : LegalModel (List Authority) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 27 "1"
       "负责英雄烈士保护工作的部门、文物主管部门"
     methods := [.literal]
     conclusion := "两类部门均受县级以上地方政府层级和职责分工限制。"
     scopeNote := "只涉及不听劝阻后的处理。" }, [.protection, .heritage]⟩

@[legal_model] def authoritiesTerms : LegalModel.EnumerationMapping authorities :=
  { entries := [("负责英雄烈士保护工作的部门", [.protection]),
                ("文物主管部门", [.heritage])] }

@[legal_model] def correction :
    LegalModel (Option Authority → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := intervention.reading.source
     methods := [.literal]
     conclusion := "不听劝阻后，具体部门还须符合县级以上地方政府层级且属于其职责。"
     scopeNote := "只查批评教育和责令改正。部门类别未核或范围外用 none，主体不符不评价其职权。"
     externalFacts := ["部门类别、是否属县级以上地方政府、职责分工、地点、活动性质、不听劝阻"] },
   fun actor level remit i h r =>
     if actor.any (fun a => authorities.expected.contains a) ∧
         level = .established ∧ remit = .established then (intervention.expected i h r).2
     else .undetermined⟩

theorem correction_iff (a : Option Authority) (l d i h r : FactStatus) :
    correction.expected a l d i h r = .established ↔
      a ≠ none ∧ l = .established ∧ d = .established ∧
      (i = .established ∧ h = .established) ∧ r = .established := by
  cases a with
  | none => simp [correction]
  | some x =>
    cases x <;> cases l <;> cases d <;>
      simp [correction, authorities, (intervention_iff i h r).2]

theorem no_authority (l d i h r : FactStatus) :
    correction.expected none l d i h r = .undetermined := rfl

/-! ## 青少年学生教育 -/

@[legal_model, legal_non_action] inductive Educator where
  | department | school
  deriving DecidableEq

@[legal_model] def educators : LegalModel (List Educator) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 17 "2"
       "教育行政部门、各级各类学校"
     methods := [.literal]
     conclusion := "两类主体都承担第二款职责。"
     scopeNote := "不据此把第一款的国民教育体系职责加给学校。" }, [.department, .school]⟩

@[legal_model] def educatorsTerms : LegalModel.EnumerationMapping educators :=
  { entries := [("教育行政部门", [.department]),
                ("各级各类学校", [.school])] }

@[legal_model] def nationalEducation : LegalModel (Option Educator → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 17 "1"
       "教育行政部门应当以青少年学生为重点，将英雄烈士事迹和精神的宣传教育纳入国民教育体系。"
     methods := [.literal]
     conclusion := "对教育行政部门同时检查纳入国民教育体系和以青少年学生为重点。"
     scopeNote := "重点不排斥其他人群。学校或身份不明、范围外时不评价本款履行。"
     externalFacts := ["主体、英烈事迹和精神宣传教育的纳入情况及教育重点"] },
   fun actor included youth =>
     if actor = some .department then included.and youth else .undetermined⟩

@[legal_model] def schoolEducation : LegalModel (Option Educator → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 17 "2"
       "教育行政部门、各级各类学校应当将英雄烈士事迹和精神纳入教育内容，组织开展纪念教育活动"
     methods := [.literal]
     conclusion := "纳入教育内容和组织纪念教育活动须分别落实。"
     scopeNote := "仅检查这两项，未评价末分句的教育成效。身份未核或范围外用 none。"
     externalFacts := ["主体、是否纳入英烈事迹和精神、是否组织纪念教育活动"] },
   fun actor included activity =>
     if actor.any (fun a => educators.expected.contains a) then included.and activity
     else .undetermined⟩

theorem education_roles (a : Option Educator) (i y c t : FactStatus) :
    (nationalEducation.expected a i y = .established ↔
      a = some .department ∧ i = .established ∧ y = .established) ∧
    (schoolEducation.expected a c t = .established ↔
      a ≠ none ∧ c = .established ∧ t = .established) := by
  cases a with
  | none => simp [nationalEducation, schoolEducation]
  | some x => cases x <;> simp [nationalEducation, schoolEducation, educators,
      FactStatus.and_eq_established_iff]

theorem education_outside (i y : FactStatus) :
    nationalEducation.expected none i y = .undetermined ∧
    schoolEducation.expected none i y = .undetermined ∧
    nationalEducation.expected (some .school) i y = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 侵害方式、传播场景和救济
逐项输入已核定的侵害事实。多个对象或场景可同时成立，未列举的传播场景须另核。
-/

@[legal_auxiliary "对有限列表作三值析取，空列表无命中"]
private def anyFact {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "列表析取确证等价于存在确证项"]
private theorem anyFact_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyFact xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyFact]
  | cons x xs ih =>
    change (f x).or (anyFact xs f) = .established ↔ _
    simp [either, ih]

@[legal_model, legal_non_action] inductive Means where
  | insult | defamation | other
  deriving DecidableEq

@[legal_model] def banMeans : LegalModel (List Means) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 22 "2"
       "侮辱、诽谤或者其他方式"
     methods := [.literal]
     conclusion := "侮辱和诽谤为明示方式，其他经核定的侵害方式也包括在内。"
     scopeNote := "仅区分侵害手段，不从表达形式推断侵害。" }, [.insult, .defamation, .other]⟩

@[legal_model] def banMeansTerms : LegalModel.EnumerationMapping banMeans :=
  { entries := [("侮辱", [.insult]),
                ("诽谤", [.defamation]),
                ("其他方式", [.other])] }

@[legal_model, legal_non_action] inductive Interest where
  | name | portrait | reputation | honor
  deriving DecidableEq

@[legal_model] def banRights : LegalModel (List Interest) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 22 "2"
       "姓名、肖像、名誉、荣誉"
     methods := [.literal]
     conclusion := "四项权益任一受侵害即可进入本条相应判断。"
     scopeNote := "仅限本条所指的英雄烈士。" }, [.name, .portrait, .reputation, .honor]⟩

@[legal_model] def banRightsTerms : LegalModel.EnumerationMapping banRights :=
  { entries := [("姓名", [.name]),
                ("肖像", [.portrait]),
                ("名誉", [.reputation]),
                ("荣誉", [.honor])] }

@[legal_model, legal_non_action] inductive Channel where
  | place | internet | broadcasting | film | publication | other
  deriving DecidableEq

@[legal_model] def channels : LegalModel (List Channel) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 22 "2"
       "公共场所、互联网或者利用广播电视、电影、出版物等"
     methods := [.literal]
     conclusion := "明列场所和媒介分别可用，等字保留其他符合本句的场景。"
     scopeNote := "其他场景须另有涵摄依据，未知不自动入列。" }, [.place, .internet, .broadcasting, .film, .publication, .other]⟩

@[legal_model] def channelsTerms : LegalModel.EnumerationMapping channels :=
  { entries := [("公共场所", [.place]),
                ("互联网", [.internet]),
                ("广播电视", [.broadcasting]),
                ("电影", [.film]),
                ("出版物", [.publication]),
                ("等", [.other])] }

@[legal_model] def publicBan :
    LegalModel ((Channel → FactStatus) → (Means → Interest → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 22 "2"
       "任何组织和个人不得在公共场所、互联网或者利用广播电视、电影、出版物等，以侮辱、诽谤或者其他方式侵害英雄烈士的姓名、肖像、名誉、荣誉。"
     methods := [.literal]
     conclusion := "同一行为既须落入本句传播场景，又须以任一所述方式侵害至少一项权益。"
     scopeNote := "适用于任何组织和个人。仅核第二句，不判断商标广告专门禁令。"
     externalFacts := ["场景是否适用、各方式与权益组合的侵害事实"] },
   fun channel injury => (anyFact channels.expected channel).and
     (anyFact banMeans.expected fun m => anyFact banRights.expected (injury m))⟩

theorem public_ban_iff (c : Channel → FactStatus) (i : Means → Interest → FactStatus) :
    publicBan.expected c i = .established ↔
      (∃ x ∈ channels.expected, c x = .established) ∧
      ∃ m ∈ banMeans.expected, ∃ r ∈ banRights.expected, i m r = .established := by
  simp only [publicBan, FactStatus.and_eq_established_iff, anyFact_iff]

example : publicBan.expected (fun c => if c = .internet then .established else .negated)
    (fun m r => if m = .other ∧ r = .honor then .established else .negated) = .established := by
  decide

/-! ## 近亲属起诉和检察机关起诉的不同条件 -/

@[legal_model] def familyRights : LegalModel (List Interest) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 25 "1"
       "姓名、肖像、名誉、荣誉"
     methods := [.literal]
     conclusion := "四项权益任一受侵害即可进入本条相应判断。"
     scopeNote := "仅限本条所指的英雄烈士。" }, [.name, .portrait, .reputation, .honor]⟩

@[legal_model] def familyRightsTerms : LegalModel.EnumerationMapping familyRights :=
  { entries := [("姓名", [.name]),
                ("肖像", [.portrait]),
                ("名誉", [.reputation]),
                ("荣誉", [.honor])] }

@[legal_model] def familySuit :
    LegalModel (FactStatus → (Interest → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 25 "1"
       "对侵害英雄烈士的姓名、肖像、名誉、荣誉的行为，英雄烈士的近亲属可以依法向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "近亲属可对任一列明侵害依法向法院起诉，不要求另证公益损害。"
     scopeNote := "仅核所问主体在本款下的起诉依据，身份不符或未明不作判断。"
     externalFacts := ["起诉人近亲属身份、各项侵害事实"] },
   fun relative injury =>
     if relative = .established then anyFact familyRights.expected injury else .undetermined⟩

theorem family_iff (k : FactStatus) (i : Interest → FactStatus) :
    familySuit.expected k i = .established ↔
      k = .established ∧ ∃ r ∈ familyRights.expected, i r = .established := by
  cases k <;> simp [familySuit, anyFact_iff]

@[legal_model] def publicRights : LegalModel (List Interest) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 25 "2"
       "姓名、肖像、名誉、荣誉"
     methods := [.literal]
     conclusion := "四项权益任一受侵害即可进入本条相应判断。"
     scopeNote := "仅限本条所指的英雄烈士。" }, [.name, .portrait, .reputation, .honor]⟩

@[legal_model] def publicRightsTerms : LegalModel.EnumerationMapping publicRights :=
  { entries := [("姓名", [.name]),
                ("肖像", [.portrait]),
                ("名誉", [.reputation]),
                ("荣誉", [.honor])] }

/-- 有无近亲属与是否提起该诉分别核定。没有近亲属时无需另证不诉。 -/
@[legal_model] def priority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 25 "2"
       "英雄烈士没有近亲属或者近亲属不提起诉讼的"
     methods := [.literal]
     conclusion := "无人和有人但不诉分别满足顺位条件。有无近亲属未明时不从暂无诉讼记录推断。"
     scopeNote := "否定起诉须核实不提起诉讼。无人却报已诉为矛盾输入。"
     externalFacts := ["是否有近亲属、近亲属就该行为提起诉讼的状态"] },
   fun kin filed => match kin with
     | .negated => if filed = .established then .undetermined else .established
     | .established => filed.not
     | .undetermined => .undetermined⟩

@[legal_model] def publicSuit :
    LegalModel (FactStatus → FactStatus → (Interest → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 25 "2"
       "英雄烈士没有近亲属或者近亲属不提起诉讼的，检察机关依法对侵害英雄烈士的姓名、肖像、名誉、荣誉，损害社会公共利益的行为向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "检察机关依法向法院起诉须核对顺位、侵害和公益损害。"
     scopeNote := "只核本款明示条件，不决定诉前程序、终结案件或最终起诉。矛盾输入整体待核。"
     externalFacts := ["亲属与起诉状态、各项侵害事实、社会公共利益损害"] },
   fun kin filed injury harm =>
     if kin = .negated ∧ filed = .established then .undetermined
     else (priority.expected kin filed).and ((anyFact publicRights.expected injury).and harm)⟩

theorem public_iff (k f : FactStatus) (i : Interest → FactStatus) (h : FactStatus) :
    publicSuit.expected k f i h = .established ↔
      ((k = .negated ∧ f ≠ .established) ∨ (k = .established ∧ f = .negated)) ∧
      (∃ r ∈ publicRights.expected, i r = .established) ∧ h = .established := by
  cases k <;> cases f <;>
    simp [publicSuit, priority, FactStatus.and_eq_established_iff, anyFact_iff, FactStatus.not]

theorem contradictory_filing (i : Interest → FactStatus) (h : FactStatus) :
    publicSuit.expected .negated .established i h = .undetermined := rfl

theorem filing_order (i : Interest → FactStatus)
    (hit : ∃ r ∈ publicRights.expected, i r = .established) :
    publicSuit.expected .established .established i .established = .negated ∧
    publicSuit.expected .established .undetermined i .established = .undetermined ∧
    publicSuit.expected .established .negated i .established = .established ∧
    publicSuit.expected .negated .undetermined i .established = .established := by
  unfold publicSuit
  simp only [(anyFact_iff _ _).mpr hit]
  exact ⟨rfl, rfl, rfl, rfl⟩

example : publicSuit.expected .undetermined .undetermined
    (fun r => if r = .name then .established else .negated) .established = .undetermined := by
  decide

example : publicSuit.expected .negated .undetermined
    (fun r => if r = .name then .established else .negated) .established = .established := by
  decide

/-! ## 民事责任与起诉顺位 -/

@[legal_model] def civilMeans : LegalModel (List Means) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 26 "1"
       "侮辱、诽谤或者其他方式"
     methods := [.literal]
     conclusion := "侮辱和诽谤为明示方式，其他经核定的侵害方式也包括在内。"
     scopeNote := "仅区分侵害手段，不从表达形式推断侵害。" }, [.insult, .defamation, .other]⟩

@[legal_model] def civilMeansTerms : LegalModel.EnumerationMapping civilMeans :=
  { entries := [("侮辱", [.insult]),
                ("诽谤", [.defamation]),
                ("其他方式", [.other])] }

@[legal_model] def civilRights : LegalModel (List Interest) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 26 "1"
       "姓名、肖像、名誉、荣誉"
     methods := [.literal]
     conclusion := "四项权益任一受侵害即可进入本条相应判断。"
     scopeNote := "仅限本条所指的英雄烈士。" }, [.name, .portrait, .reputation, .honor]⟩

@[legal_model] def civilRightsTerms : LegalModel.EnumerationMapping civilRights :=
  { entries := [("姓名", [.name]),
                ("肖像", [.portrait]),
                ("名誉", [.reputation]),
                ("荣誉", [.honor])] }

@[legal_model] def civil :
    LegalModel ((Means → Interest → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-05-01"⟩ 26 "1"
       "以侮辱、诽谤或者其他方式侵害英雄烈士的姓名、肖像、名誉、荣誉，损害社会公共利益的，依法承担民事责任"
     methods := [.literal]
     conclusion := "任一方式侵害任一权益并损害社会公共利益，命中本句民事责任条件。"
     scopeNote := "不要求近亲属先不起诉，不裁断具体责任方式、治安或刑事责任。"
     externalFacts := ["侵害方式与权益的对应事实、社会公共利益损害"] },
   fun injury harm =>
     (anyFact civilMeans.expected fun m => anyFact civilRights.expected (injury m)).and harm⟩

theorem civil_iff (i : Means → Interest → FactStatus) (h : FactStatus) :
    civil.expected i h = .established ↔
      (∃ m ∈ civilMeans.expected, ∃ r ∈ civilRights.expected, i m r = .established) ∧
      h = .established := by
  simp only [civil, FactStatus.and_eq_established_iff, anyFact_iff]

/-- 同一侵害，近亲属已诉只改变检察机关的顺位，不消除民事责任条件。 -/
theorem filing_not_immunity (i : Means → Interest → FactStatus)
    (hit : civil.expected i .established = .established) :
    let facts := fun r => anyFact civilMeans.expected (fun m => i m r)
    familySuit.expected .established facts = .established ∧
    publicSuit.expected .established .established facts .established = .negated ∧
    publicSuit.expected .established .negated facts .established = .established ∧
    civil.expected i .negated = .negated := by
  obtain ⟨⟨m, hm, r, hr, h⟩, _⟩ := (civil_iff _ _).mp hit
  have witness := (anyFact_iff civilMeans.expected (fun a => i a r)).mpr ⟨m, hm, h⟩
  refine ⟨(family_iff _ _).mpr ⟨rfl, r, hr, witness⟩, ?_, (public_iff _ _ _ _).mpr
    ⟨Or.inr ⟨rfl, rfl⟩, ⟨r, hr, witness⟩, rfl⟩, ?_⟩
  · rfl
  · change FactStatus.and _ .negated = .negated
    cases anyFact civilMeans.expected (fun m => anyFact civilRights.expected (i m)) <;> rfl

-- 同一专题包含多款相似列举，逐组防止引用错条或错款。
example : [freeAccess.reading.source,
           access.reading.source].map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(9, "1"), (9, "2")] := rfl

example : [harmfulActivity.reading.source,
           propertyScope.reading.source,
           propertyBan.reading.source].map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(10, "2"), (10, "2"), (10, "2")] := rfl

example : [educators.reading.source,
           nationalEducation.reading.source,
           schoolEducation.reading.source].map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(17, "2"), (17, "1"), (17, "2")] := rfl

example : [banMeans.reading.source,
           banRights.reading.source,
           channels.reading.source,
           publicBan.reading.source].map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(22, "2"), (22, "2"), (22, "2"), (22, "2")] := rfl

example : [familyRights.reading.source,
           familySuit.reading.source,
           publicRights.reading.source,
           priority.reading.source,
           publicSuit.reading.source].map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(25, "1"), (25, "1"), (25, "2"), (25, "2"), (25, "2")] := rfl

example : [civilMeans.reading.source,
           civilRights.reading.source,
           civil.reading.source].map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(26, "1"), (26, "1"), (26, "1")] := rfl

example : [intervention.reading.source,
           authorities.reading.source].map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(27, "1"), (27, "1")] := rfl

end CnLaw.Semantics.HeroesMartyrs.MemorialAndRemedies

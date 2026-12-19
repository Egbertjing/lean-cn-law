import CnLaw.Semantics.Social.EmploymentPromotion.EqualRecruitment

/-!
# 《中华人民共和国就业促进法》就业援助、免费服务、中介准入和职工培训
2008-01-01 施行，采用 2015-04-24 修正施行文本，复用平等招用专题的版别。
https://www.jyg.gov.cn/rsj/zwxxgk/zc/gjfg/jycy/art/2022/art_e4fecc8f78e7429ab0c267e397024588.html

先查第52条个人条件如何影响第35、53条，再查第56条家庭申请。
第40条区分设立条件、申请顺序和执业禁令。第47、67条分开核对履行与责任。
事实均按同一事项、主体和核查时点取证，证据冲突的单项填未定。
-/

namespace CnLaw.Semantics.EmploymentPromotion.Services
open CnLaw CnLaw.Organization CnLaw.Semantics.EqualRecruitment
open FactStatus

@[legal_auxiliary "三值析取的成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = established ↔ a = established ∨ b = established := by
  cases a <;> cases b <;> decide

/-! ## 个人援助条件与两种服务 -/

@[legal_model, legal_non_action] inductive Cause where
  | health | skills | familyFactor | land | other
  deriving DecidableEq

@[legal_model] def causes : LegalModel (List Cause) :=
  ⟨{ source := family.source .v2015 52 "2" "身体状况、技能水平、家庭因素、失去土地等原因"
     methods := [.literal]
     conclusion := "等原因保留其他致困原因。"
     scopeNote := "只列原因类别，不能据此直接认定个人身份。" },
   [.health, .skills, .familyFactor, .land, .other]⟩

@[legal_model] def causeMapping : LegalModel.EnumerationMapping causes where
  entries := [("身体状况", [.health]), ("技能水平", [.skills]), ("家庭因素", [.familyFactor]),
    ("失去土地", [.land]), ("等原因", [.other])]

/-- 每类事实均指该原因已导致就业困难。持续时间是否达标与目前仍未就业分别取证。
省级范围按适用地区规定核定，不在此设统一月数。 -/
@[legal_model] structure Person where
  difficultyDueTo : Cause → FactStatus
  durationMet : FactStatus
  stillJobless : FactStatus
  provincialScope : FactStatus

@[legal_model] def difficulty : LegalModel (Person → FactStatus) :=
  ⟨{ source := family.source .v2015 52 "2" "就业困难人员是指因身体状况、技能水平、家庭因素、失去土地等原因难以实现就业，以及连续失业一定时间仍未能实现就业的人员。就业困难人员的具体范围，由省、自治区、直辖市人民政府根据本行政区域的实际情况规定。"
     methods := [.literal]
     conclusion := "以及连接两类人员。原因致困或连续失业达期且仍未就业，再核省级具体范围。"
     scopeNote := "仅查本款条件，不代替认定手续。"
     externalFacts := ["各类原因与就业困难的因果联系、连续失业期间、就业现状及省级范围。"] },
   fun p =>
     let causal := causes.expected.foldr (fun c acc => (p.difficultyDueTo c).or acc) negated
     p.provincialScope.and (causal.or (p.durationMet.and p.stillJobless))⟩

theorem difficulty_iff (p : Person) :
    difficulty.expected p = established ↔ p.provincialScope = established ∧
      ((∃ c, p.difficultyDueTo c = established) ∨
        p.durationMet = established ∧ p.stillJobless = established) := by
  simp only [difficulty, causes, List.foldr, and_eq_established_iff, either]
  constructor
  · rintro ⟨h, (h' | h')⟩
    · refine ⟨h, .inl ?_⟩
      rcases h' with a | a | a | a | a | a
      · exact ⟨.health, a⟩
      · exact ⟨.skills, a⟩
      · exact ⟨.familyFactor, a⟩
      · exact ⟨.land, a⟩
      · exact ⟨.other, a⟩
      · contradiction
    · exact ⟨h, .inr h'⟩
  · rintro ⟨h, (⟨c, hc⟩ | ht)⟩
    · cases c <;> simp [h, hc]
    · simp [h, ht]

/-- 两条路径均可单独成立。仅曾长期失业、现已就业，不能走第二条路径。 -/
theorem independent_routes (x : FactStatus) :
    difficulty.expected ⟨fun _ => negated, established, x, established⟩ = x ∧
    difficulty.expected ⟨fun c => if c = .land then established else negated,
      negated, established, x⟩ = x := by
  cases x <;> decide

@[legal_model, legal_non_action] inductive Service where
  | advice | information | guidanceOrPlacement | assistance | registration | other
  deriving DecidableEq

@[legal_model] def services : LegalModel (List Service) :=
  ⟨{ source := family.source .v2015 35 "1" "县级以上人民政府建立健全公共就业服务体系，设立公共就业服务机构，为劳动者免费提供下列服务："
     supporting := [
       ⟨family.source .v2015 35 "1.1" "（一）就业政策法规咨询；", .relatedProvision, "第1项。"⟩,
       ⟨family.source .v2015 35 "1.2" "（二）职业供求信息、市场工资指导价位信息和职业培训信息发布；", .relatedProvision, "第2项。"⟩,
       ⟨family.source .v2015 35 "1.3" "（三）职业指导和职业介绍；", .relatedProvision, "第3项。"⟩,
       ⟨family.source .v2015 35 "1.4" "（四）对就业困难人员实施就业援助；", .relatedProvision, "第4项。"⟩,
       ⟨family.source .v2015 35 "1.5" "（五）办理就业登记、失业登记等事务；", .relatedProvision, "第5项。"⟩,
       ⟨family.source .v2015 35 "1.6" "（六）其他公共就业服务。", .relatedProvision, "第6项。"⟩]
     methods := [.literal]
     conclusion := "各项独立，第三项包括职业指导或职业介绍，第五、六项保留开放范围。"
     scopeNote := "限向劳动者提供的公共就业服务，按项归类，未命中不推定允许收费。" },
   [.advice, .information, .guidanceOrPlacement, .assistance, .registration, .other]⟩

@[legal_model] def servicesMapping : LegalModel.EnumerationMapping services where
  entries := [
    ("就业政策法规咨询", [.advice]),
    ("职业供求信息、市场工资指导价位信息和职业培训信息发布", [.information]),
    ("职业指导和职业介绍", [.guidanceOrPlacement]),
    ("对就业困难人员实施就业援助", [.assistance]),
    ("办理就业登记、失业登记等事务", [.registration]),
    ("其他公共就业服务", [.other])]

@[legal_model] def free : LegalModel (FactStatus → Person → (Service → FactStatus) → FactStatus) :=
  ⟨{ source := services.reading.source
     supporting := services.reading.supporting ++
       [⟨difficulty.reading.source, .relatedProvision, "第四项的个人条件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "仅第四项援助需核就业困难身份。其他项目独立触发免费要求。"
     scopeNote := "主体或服务对象不明、不符时不判断。第六项须有独立的其他公共服务依据。"
     externalFacts := ["公共就业服务机构向劳动者提供服务的场景、项目归类及个人条件。"] },
   fun inScope p item =>
     if inScope = established then
       services.expected.foldr (fun i acc =>
         (if i = .assistance then (item i).and (difficulty.expected p) else item i).or acc) negated
     else undetermined⟩

theorem free_iff (s : FactStatus) (p : Person) (f : Service → FactStatus) :
    free.expected s p f = established ↔ s = established ∧
      (f .advice = established ∨ f .information = established ∨
       f .guidanceOrPlacement = established ∨
       (f .assistance = established ∧ difficulty.expected p = established) ∨
       f .registration = established ∨ f .other = established) := by
  cases s <;> simp [free, services, either, and_eq_established_iff]

theorem assistance_only (p : Person) :
    free.expected established p (fun i => if i = .assistance then established else negated) =
      difficulty.expected p := by
  simp [free, services, established_and]
  cases difficulty.expected p <;> rfl

@[legal_model] def priority : LegalModel (Person → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2015 53 "1" "政府投资开发的公益性岗位，应当优先安排符合岗位要求的就业困难人员。"
     supporting := [⟨difficulty.reading.source, .relatedProvision, "就业困难人员条件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "政府投资开发的公益性岗位还须核对个人身份和岗位要求。"
     scopeNote := "优先安排不证明已安置，不判断岗位补贴。"
     externalFacts := ["岗位性质、投资开发主体及个人是否符合岗位要求。"] },
   fun p post fit => post.and (fit.and (difficulty.expected p))⟩

theorem priority_iff (p : Person) (post fit : FactStatus) :
    priority.expected p post fit = established ↔ post = established ∧ fit = established ∧
      free.expected established p (fun i => if i = .assistance then established else negated) =
        established := by
  rw [assistance_only]
  simp only [priority, and_eq_established_iff]

/-! ## 第56条第2款，申请资格、确认后义务和履行人数 -/

/-- 名单只收法定劳动年龄内成员，每项记录该人是否失业。未核齐名单和空名单
都不能仅靠列表上的全称判断认定资格。 -/
@[legal_model] structure Household where
  urban : FactStatus
  rosterVerified : FactStatus
  unemployed : List FactStatus

@[legal_model] def application : LegalModel (Household → FactStatus) :=
  ⟨{ source := family.source .v2015 56 "2"
       "法定劳动年龄内的家庭人员均处于失业状况的城市居民家庭，可以向住所地街道、社区公共就业服务机构申请就业援助。"
     methods := [.literal]
     conclusion := "逐人核对失业状态，不将年龄外人员或第1款的就业需求另作申请条件。"
     scopeNote := "仅核本款向住所地机构申请的依据。无年龄内成员时留待核实适用口径。"
     assumptions := ["空名单不自动满足均失业，也不据此否定申请权。"]
     externalFacts := ["城市居民家庭、法定劳动年龄内成员名单及其失业事实。"] },
   fun h => if h.rosterVerified = established ∧ h.unemployed ≠ [] then
       h.urban.and (FactStatus.all h.unemployed) else undetermined⟩

theorem application_iff (h : Household) :
    application.expected h = established ↔ h.rosterVerified = established ∧
      h.unemployed ≠ [] ∧ h.urban = established ∧
      ∀ x ∈ h.unemployed, x = established := by
  simp only [application]
  split
  · rename_i h'
    simp [h'.1, h'.2, and_eq_established_iff, all_eq_established_iff]
  · grind

theorem roster_boundary (xs : List FactStatus) (u v : FactStatus) :
    application.expected ⟨u, v, []⟩ = undetermined ∧
    application.expected ⟨established, established, negated :: xs⟩ = negated ∧
    application.expected ⟨established, established,
      undetermined :: xs.map (fun _ => established)⟩ = undetermined := by
  have h : FactStatus.all (xs.map (fun _ => established)) = established :=
    all_eq_established_iff _ |>.mpr (by simp)
  simp [application, FactStatus.all, h, FactStatus.and]

/-- 按同一申请查住所地机构受理路径与确认属实。肯定确认与申请或资格明确相悖时，
不替机构判断确认效力。未申请也不推定不存在其他主动援助义务。 -/
@[legal_model] def offerDuty : LegalModel (Household → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2015 56 "2"
       "街道、社区公共就业服务机构经确认属实的，应当为该家庭中至少一人提供适当的就业岗位。"
     supporting := [⟨application.reading.source, .relatedProvision, "前句的家庭资格与申请去向。"⟩]
     methods := [.literal, .systematic]
     conclusion := "沿申请路径，合资格家庭已向住所地机构申请且经确认属实，触发提供适当岗位义务。"
     scopeNote := "仅此申请路径，确认与申请或资格冲突时未决。"
     externalFacts := ["向住所地街道或社区公共就业服务机构申请、该机构确认属实。"] },
   fun h filed confirmed =>
     let basis := (application.expected h).and filed
     if basis = negated ∧ confirmed = established then undetermined
     else basis.and confirmed⟩

theorem offer_iff (h : Household) (f c : FactStatus) :
    offerDuty.expected h f c = established ↔
      application.expected h = established ∧ f = established ∧ c = established := by
  simp only [offerDuty]
  cases application.expected h <;> cases f <;> cases c <;> decide

theorem confirmation_limit (h : Household) (f : FactStatus) :
    offerDuty.expected h negated established = undetermined ∧
    (application.expected h = negated → offerDuty.expected h f established = undetermined) ∧
    (application.expected h = established →
      offerDuty.expected h established undetermined = undetermined) := by
  simp only [offerDuty]
  cases application.expected h <;> cases f <;> decide

@[legal_model] def fulfilled : LegalModel (Household → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := offerDuty.reading.source
     supporting := offerDuty.reading.supporting
     methods := [.literal]
     conclusion := "至少一人包括一人，按获适当岗位提供的家庭成员去重计数。"
     scopeNote := "只在义务确定后核履行，不推定已实现就业。人数不明或资料冲突传入空值。"
     externalFacts := ["实际获提供适当岗位的本家庭人数，按成员身份及岗位适当性核定。"] },
   fun h f c n => if offerDuty.expected h f c = established then
     match n with
     | none => undetermined
     | some k => FactStatus.ofBool (decide (1 ≤ k))
   else undetermined⟩

theorem offer_count (h : Household) (f c : FactStatus) (n : Option Nat) :
    (fulfilled.expected h f c n = established ↔
      offerDuty.expected h f c = established ∧ ∃ k, n = some k ∧ 1 ≤ k) ∧
    (fulfilled.expected h f c n = undetermined ↔
      offerDuty.expected h f c ≠ established ∨ n = none) := by
  simp only [fulfilled]
  cases offerDuty.expected h f c <;> cases n with
  | none => decide
  | some k => cases k <;> simp [ofBool]

theorem offer_endpoints (h : Household) (f c : FactStatus)
    (d : offerDuty.expected h f c = established) :
    fulfilled.expected h f c (some 0) = negated ∧
    fulfilled.expected h f c (some 1) = established ∧
    fulfilled.expected h f c (some 2) = established := by
  simp [fulfilled, d, ofBool]

/-! ## 第40条，普通设立条件、程序与执业 -/

@[legal_model, legal_non_action] inductive Requirement where
  | governance | resources | staff | other
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := family.source .v2015 40 "1" "设立职业中介机构应当具备下列条件："
     supporting := [
       ⟨family.source .v2015 40 "1.1" "（一）有明确的章程和管理制度；", .relatedProvision, "第1项。"⟩,
       ⟨family.source .v2015 40 "1.2" "（二）有开展业务必备的固定场所、办公设施和一定数额的开办资金；", .relatedProvision, "第2项。"⟩,
       ⟨family.source .v2015 40 "1.3" "（三）有一定数量具备相应职业资格的专职工作人员；", .relatedProvision, "第3项。"⟩,
       ⟨family.source .v2015 40 "1.4" "（四）法律、法规规定的其他条件。", .relatedProvision, "第4项。"⟩]
     methods := [.literal]
     conclusion := "四项累积，其他条件限法律、法规规定。"
     scopeNote := "仅核普通设立要件。开办资金和合资格专职人员数量不在此固定。" },
   [.governance, .resources, .staff, .other]⟩

@[legal_model] def requirementsMapping : LegalModel.EnumerationMapping requirements where
  entries := [
    ("有明确的章程和管理制度", [.governance]),
    ("有开展业务必备的固定场所、办公设施和一定数额的开办资金", [.resources]),
    ("有一定数量具备相应职业资格的专职工作人员", [.staff]),
    ("法律、法规规定的其他条件", [.other])]

@[legal_model] structure Setup where
  charter : FactStatus
  management : FactStatus
  premises : FactStatus
  facilities : FactStatus
  capital : FactStatus
  qualifiedStaffEnough : FactStatus
  otherRequirementsMet : FactStatus

@[legal_model] def setupTest : LegalModel (Setup → FactStatus) :=
  ⟨{ source := requirements.reading.source
     supporting := requirements.reading.supporting
     methods := [.literal]
     conclusion := "章程与管理制度并查，必备固定场所、办公设施和开办资金缺一不可。"
     scopeNote := "只查第1款，不能推出已经取得许可。"
     externalFacts := ["章程和制度明确性、业务所需资源、具相应职业资格专职人员是否足数、其他法定条件是否均满足。"] },
   fun x => FactStatus.all (requirements.expected.map fun
     | .governance => x.charter.and x.management
     | .resources => x.premises.and (x.facilities.and x.capital)
     | .staff => x.qualifiedStaffEnough
     | .other => x.otherRequirementsMet)⟩

theorem setup_iff (x : Setup) :
    setupTest.expected x = established ↔ x.charter = established ∧
      x.management = established ∧ x.premises = established ∧ x.facilities = established ∧
      x.capital = established ∧ x.qualifiedStaffEnough = established ∧
      x.otherRequirementsMet = established := by
  simp [setupTest, requirements, FactStatus.all, and_eq_established_iff, and_assoc]

/-- 事件序位仅表示先后，同一序位表示确定同时，不能分辨先后的同日材料传空值。 -/
@[legal_model] def sequenceTest : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := family.source .v2015 40 "2" "设立职业中介机构应当在工商行政管理部门办理登记后，向劳动行政部门申请行政许可。"
     methods := [.literal]
     conclusion := "登记完成须严格早于向劳动行政部门申请许可。"
     scopeNote := "缺任一事件序位不能核定先后，不评价许可效力。"
     externalFacts := ["同次设立的工商登记完成及许可申请事件序位。"] },
   fun registration request => match registration, request with
     | some r, some q => ofBool (decide (r < q))
     | _, _ => undetermined⟩

theorem sequence_iff (r q : Option Nat) :
    (sequenceTest.expected r q = established ↔ ∃ a b, r = some a ∧ q = some b ∧ a < b) ∧
    (sequenceTest.expected r q = undetermined ↔ r = none ∨ q = none) := by
  cases r <;> cases q <;> simp [sequenceTest, ofBool] <;> split <;> simp_all

theorem sequence_edges (k : Nat) :
    sequenceTest.expected (some (k+1)) (some k) = negated ∧
    sequenceTest.expected (some (k+1)) (some (k+1)) = negated ∧
    sequenceTest.expected (some (k+1)) (some (k+2)) = established := by
  simp [sequenceTest, ofBool, show ¬ k+1 < k by omega]

@[legal_model] def barred : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2015 40 "3" "未经依法许可和登记的机构，不得从事职业中介活动。"
     supporting := [⟨sequenceTest.reading.source, .relatedProvision, "申请与取得许可分开。"⟩]
     methods := [.literal, .systematic]
     conclusion := "依法登记和许可须兼备，任缺其一即受本款执业禁止。"
     scopeNote := "仅查一般禁令，不从双证齐备推定全部合法，不推算处罚。"
     externalFacts := ["机构在执业时登记、许可各自的合法有效状态。"] },
   fun registered licensed => (registered.and licensed).not⟩

theorem barred_iff (r l : FactStatus) :
    barred.expected r l = established ↔ r = negated ∨ l = negated := by
  cases r <;> cases l <;> decide

theorem request_insufficient (k : Nat) (l : FactStatus) :
    sequenceTest.expected (some k) (some (k+1)) = established ∧
    barred.expected established l = l.not := by
  simp [sequenceTest, ofBool, barred, established_and]

/-- 是否有适用于当前问题的国家特别规定，分别核对两类机构。 -/
@[legal_model] def ordinary : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2015 40 "4" "国家对外商投资职业中介机构和向劳动者提供境外就业服务的职业中介机构另有规定的，依照其规定。"
     supporting := [⟨setupTest.reading.source, .relatedProvision, "一般条件。"⟩,
       ⟨sequenceTest.reading.source, .relatedProvision, "登记与申请。"⟩,
       ⟨barred.reading.source, .relatedProvision, "执业禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "两类机构分别配对相应国家特别规定，仅在两条转致均排除时沿用一般判断。"
     scopeNote := "逐问题调用，转致成立或待查时不代判特别规定。"
     externalFacts := ["外商投资、向劳动者提供境外就业服务、各类适用的国家特别规定、相应一般判断。"] },
   fun foreign overseas foreignRule overseasRule result =>
     if (foreign.and foreignRule).or (overseas.and overseasRule) = negated then result
     else undetermined⟩

theorem ordinary_iff (a b x y r : FactStatus) (hr : r ≠ undetermined) :
    ordinary.expected a b x y r = r ↔
      (a = negated ∨ x = negated) ∧ (b = negated ∨ y = negated) := by
  have hn (p q : FactStatus) : p.and q = negated ↔ p = negated ∨ q = negated := by
    cases p <;> cases q <;> decide
  simp [ordinary, or_eq_negated_iff, hn, Ne.symm hr]
  grind

example : ordinary.expected established negated negated established established = established ∧
    ordinary.expected established negated undetermined established negated = undetermined ∧
    ordinary.expected negated established negated established established = undetermined := by decide

/-! ## 第47条第3款的履行与第67条的处理依据 -/

@[legal_model] structure Training where
  enterprise : FactStatus
  setAsideAsRequired : FactStatus
  skillsTraining : FactStatus
  continuingEducation : FactStatus

@[legal_model] def trained : LegalModel (Training → FactStatus) :=
  ⟨{ source := family.source .v2015 47 "3" "企业应当按照国家有关规定提取职工教育经费，对劳动者进行职业技能培训和继续教育培训。"
     methods := [.literal]
     conclusion := "企业须按规定提取经费，并对劳动者开展职业技能和继续教育两类培训。"
     scopeNote := "合查三项履行事实，主体不符或未明则不判断。不推定经费比例或挪用事实。"
     externalFacts := ["企业身份、按国家规定提取的情况、两类培训的实际开展情况。"] },
   fun t => if t.enterprise = established then
     t.setAsideAsRequired.and (t.skillsTraining.and t.continuingEducation) else undetermined⟩

theorem trained_iff (t : Training) :
    trained.expected t = established ↔ t.enterprise = established ∧
      t.setAsideAsRequired = established ∧ t.skillsTraining = established ∧
      t.continuingEducation = established := by
  cases h : t.enterprise <;> simp [trained, h, and_eq_established_iff]

@[legal_model] def correction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2015 67 "1" "违反本法规定，企业未按照国家规定提取职工教育经费，或者挪用职工教育经费的，由劳动行政部门责令改正，并依法给予处罚。"
     supporting := [⟨trained.reading.source, .relatedProvision, "按国家规定提取的义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未按规定提取或挪用任一成立，劳动行政部门责令改正并依法处罚。"
     scopeNote := "仅判断处理依据，不定具体处罚。培训缺失本身不能推定挪用。"
     externalFacts := ["企业身份、是否按规定提取及挪用事实。未按规定提取包括提取不足。"] },
   fun enterprise setAside diverted => if enterprise = established then
     setAside.not.or diverted else undetermined⟩

theorem correction_iff (e a d : FactStatus) :
    correction.expected e a d = established ↔ e = established ∧
      (a = negated ∨ d = established) := by
  cases e <;> cases a <;> cases d <;> decide

/-- 培训不全不能代替挪用证据。即使两类培训都做了，仍须核挪用。 -/
theorem training_and_diversion (d x : FactStatus) :
    trained.expected ⟨established, established, x, negated⟩ = negated ∧
    trained.expected ⟨established, established, established, established⟩ = established ∧
    correction.expected established established d = d ∧
    correction.expected established negated d = established := by
  cases d <;> cases x <;> decide

example (a b c d : FactStatus) :
    trained.expected ⟨negated, a, b, c⟩ = undetermined ∧
    correction.expected negated a d = undetermined := by exact ⟨rfl, rfl⟩

-- 条号误移不会改变计算结果，另外回归各主引文及两组分项的定位。
example :
    [causes.reading.source, difficulty.reading.source, services.reading.source,
     priority.reading.source, application.reading.source, offerDuty.reading.source,
     requirements.reading.source, sequenceTest.reading.source, barred.reading.source,
     ordinary.reading.source, trained.reading.source, correction.reading.source].map
        (fun s => (s.provision.article, s.provision.paragraph)) =
      [(52, "2"), (52, "2"), (35, "1"), (53, "1"), (56, "2"), (56, "2"),
       (40, "1"), (40, "2"), (40, "3"), (40, "4"), (47, "3"), (67, "1")] ∧
    services.reading.supporting.map (fun s =>
        (s.source.provision.article, s.source.provision.paragraph)) =
      [(35, "1.1"), (35, "1.2"), (35, "1.3"), (35, "1.4"), (35, "1.5"), (35, "1.6")] ∧
    requirements.reading.supporting.map (fun s =>
        (s.source.provision.article, s.source.provision.paragraph)) =
      [(40, "1.1"), (40, "1.2"), (40, "1.3"), (40, "1.4")] := by decide

end CnLaw.Semantics.EmploymentPromotion.Services

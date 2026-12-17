import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国人口与计划生育法》生育调节、家庭扶助与托育服务
2021-08-20 第二次修正并施行。第18、21、28、31、32、41、46条选款。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202306/t20230625_3144425.html
同一家庭、机构或管理事项内分别核实各项事实。证据不足或抵触记未定。
否定只表示该项条件不成立，不判断其他依据、处罚或最终待遇。
-/
namespace CnLaw.Semantics.Administrative.PopulationPlanningServices.FamilySupport
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 对一对夫妻拟再生育一个子女，单看一般许可。已生育数按子女计。 -/
@[legal_model] def ordinary : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "1" "一对夫妻可以生育三个子女。"
     methods := [.literal]
     conclusion := "计入拟生育的一个子女后，三个仍在一般许可内。"
     scopeNote := "不判断多胎妊娠、计数争议或再生育条件。"
     externalFacts := ["按适用口径核定的既有子女数，未核定用 none。"] },
   fun count => match count with
     | none => .undetermined
     | some n => if n + 1 ≤ 3 then .established else .negated⟩

theorem count_boundary (n : Nat) :
    (ordinary.expected (some n) = .established ↔ n < 3) ∧
    (ordinary.expected (some n) = .negated ↔ 3 ≤ n) ∧
    ordinary.expected (some 2) = .established ∧ ordinary.expected (some 3) = .negated ∧
    ordinary.expected (some 4) = .negated := by
  simp [ordinary] <;> omega

theorem count_unknown (n : Option Nat) :
    ordinary.expected n = .undetermined ↔ n = none := by
  cases n <;> simp [ordinary] <;> split <;> decide

/-- 两项授权分别定位，机构类别复用宪法模型，地域层级另核。 -/
@[legal_model] def furtherMakers : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "2"
       "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。"
     methods := [.literal]
     conclusion := "再生育办法的制定机关为省级人大或其常委会。"
     scopeNote := "只列机关类别，须另核省级范围。" },
   [localCongressType, localStandingCommitteeType]⟩

@[legal_model] def furtherTerms : LegalModel.EnumerationMapping furtherMakers :=
  { entries := [("省、自治区、直辖市人民代表大会", [localCongressType]),
      ("其常务委员会", [localStandingCommitteeType])] }

@[legal_model, legal_organization_use] def furtherRefs : OrganizationReferences furtherTerms :=
  ⟨fun org => some (.organizationType org)⟩

@[legal_model] def minorityMakers : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "3"
       "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。"
     methods := [.literal]
     conclusion := "少数民族具体办法同由省级人大或其常委会规定。"
     scopeNote := "本款没有直接赋予一方为少数民族的夫妻额外名额。" },
   [localCongressType, localStandingCommitteeType]⟩

@[legal_model] def minorityTerms : LegalModel.EnumerationMapping minorityMakers :=
  { entries := [("省、自治区、直辖市人民代表大会", [localCongressType]),
      ("其常务委员会", [localStandingCommitteeType])] }

@[legal_model, legal_organization_use] def minorityRefs : OrganizationReferences minorityTerms :=
  ⟨fun org => some (.organizationType org)⟩

@[legal_model] def makerCheck : LegalModel (FactStatus → Option OrgType → FactStatus × FactStatus) :=
  ⟨{ source := furtherMakers.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨minorityMakers.reading.source, .relatedProvision, "核对少数民族具体办法的权限。"⟩]
     conclusion := "依次检查两款明示授权，机关类别和省级层级必须同时符合。"
     scopeNote := "仅判断是否列入授权，不裁定文件效力。"
     externalFacts := ["省级指省、自治区或直辖市，机关类别未知用 none。"] },
   fun provincial actor => match actor with
     | none => (.undetermined, .undetermined)
     | some org => (provincial.and (.ofBool (furtherMakers.expected.contains org)),
         provincial.and (.ofBool (minorityMakers.expected.contains org)))⟩

theorem maker_limits (level : FactStatus) :
    makerCheck.expected level (some localCongressType) = (level, level) ∧
    makerCheck.expected level (some localStandingCommitteeType) = (level, level) ∧
    makerCheck.expected level (some localGovernmentType) = (.negated, .negated) ∧
    makerCheck.expected level none = (.undetermined, .undetermined) := by
  cases level <;> decide

/-- 只比较同一再生育请求能否提出。两地结论相反而规则差异未证实时不选边。 -/
@[legal_model] def request : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "4"
       "夫妻双方户籍所在地的省、自治区、直辖市之间关于再生育子女的规定不一致的，按照有利于当事人的原则适用。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "2"
       "符合法律、法规规定条件的，可以要求安排再生育子女。", .relatedProvision, "比较的是请求条件。"⟩]
     conclusion := "规定不一致时任一方满足即可。否则仅采两边一致的资格结论。"
     scopeNote := "不推出批准或其他待遇，不比较多项利益。"
     externalFacts := ["两地规定是否不一致、同一夫妻依各地规则是否符合条件。"] },
   fun different a b => if different = .established then a.or b
     else if a = b then a else .undetermined⟩

theorem favorable_iff (a b : FactStatus) :
    request.expected .established a b = .established ↔
      a = .established ∨ b = .established := either a b

theorem inconsistent_inputs (d a b : FactStatus) (hd : d ≠ .established) (hab : a ≠ b) :
    request.expected d a b = .undetermined := by simp [request, hd, hab]

/-- 超出一般许可仍可提出请求，不能从人数推出禁止。 -/
theorem beyond_three (n : Nat) (h : 3 ≤ n) (other : FactStatus) :
    ordinary.expected (some n) = .negated ∧
    request.expected .established other .established = .established :=
  ⟨(count_boundary n).2.1.mpr h, (favorable_iff _ _).mpr (.inr rfl)⟩

/-- 第21条只核免费服务范围。 -/
@[legal_model] def freeService : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 21 "1"
       "实行计划生育的育龄夫妻免费享受国家规定的基本项目的计划生育技术服务。"
     methods := [.literal]
     conclusion := "免费范围同时受夫妻资格、实行计划生育与基本项目限制。"
     scopeNote := "不处理经费来源。"
     externalFacts := ["育龄夫妻身份、是否实行计划生育、是否为国家规定的基本项目。"] },
   fun couple planning basic => (couple.and planning).and basic⟩

theorem free_iff (c p b : FactStatus) :
    freeService.expected c p b = .established ↔
      (c = .established ∧ p = .established) ∧ b = .established := by
  simp only [freeService, FactStatus.and_eq_established_iff]

/-- 第28条分别检查标准符合性和向法定部门备案的履行情况。 -/
@[legal_model] def nursery : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 28 "3"
       "托育机构的设置和服务应当符合托育服务相关标准和规范。托育机构应当向县级人民政府卫生健康主管部门备案。"
     methods := [.literal]
     conclusion := "设置与服务均须符合标准规范，另查是否已向指定部门备案。"
     scopeNote := "主体未确认时两项均待核。不从备案情况推断服务质量。"
     externalFacts := ["托育机构身份、设置达标、服务达标、已向县级人民政府卫生健康主管部门备案。"] },
   fun institution setup service filed =>
     if institution = .established then (setup.and service, filed)
     else (.undetermined, .undetermined)⟩

theorem nursery_compliance (i a b f : FactStatus) :
    nursery.expected i a b f = (.established, .established) ↔
      i = .established ∧ (a = .established ∧ b = .established) ∧ f = .established := by
  by_cases h : i = .established <;> simp [nursery, h, FactStatus.and_eq_established_iff]

theorem filing_independent (a f : FactStatus) :
    nursery.expected .established a .negated f = (.negated, f) ∧
    nursery.expected .established .established .established f = (.established, f) := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- 第31条发证条件、实际获证与单位执行义务分别核定。 -/
@[legal_model] def issue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "1"
       "在国家提倡一对夫妻生育一个子女期间，自愿终身只生育一个子女的夫妻，国家发给《独生子女父母光荣证》。"
     methods := [.literal]
     conclusion := "历史政策期间与夫妻自愿终身只生育一个子女共同限定发证。"
     scopeNote := "不推定已经领证或现时可补证。"
     externalFacts := ["政策期间与夫妻自愿终身只生育一个子女的事实。"] },
   fun period voluntary => period.and voluntary⟩

@[legal_model] def reward : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "2"
       "获得《独生子女父母光荣证》的夫妻，按照国家和省、自治区、直辖市有关规定享受独生子女父母奖励。"
     methods := [.literal]
     conclusion := "具体奖励须结合获证事实和适用规定核定。"
     scopeNote := "不计算金额。"
     externalFacts := ["夫妻获证、符合该奖励适用的国家及省级有关规定。"] },
   fun certificate applicable => certificate.and applicable⟩

@[legal_model] def employer : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "3"
       "法律、法规或者规章规定给予获得《独生子女父母光荣证》的夫妻奖励的措施中由其所在单位落实的，有关单位应当执行。"
     methods := [.systematic, .literal]
     supporting := [⟨reward.reading.source, .relatedProvision, "同一夫妻与同一奖励的适用性。"⟩]
     conclusion := "核对具体奖励及法律、法规或者规章是否指定所在单位落实。"
     scopeNote := "只查所在单位对该项奖励的义务。"
     externalFacts := ["获证、奖励适用、该措施依法由所在单位落实。"] },
   fun cert applicable assigned => (reward.expected cert applicable).and assigned⟩

theorem employer_iff (c r a : FactStatus) :
    employer.expected c r a = .established ↔
      (c = .established ∧ r = .established) ∧ a = .established := by
  simp only [employer, reward, FactStatus.and_eq_established_iff]

theorem issue_not_receipt (p v : FactStatus) :
    (issue.expected p v = .established ↔ p = .established ∧ v = .established) ∧
    employer.expected .undetermined .established .established = .undetermined ∧
    employer.expected .established .established .negated = .negated :=
  ⟨FactStatus.and_eq_established_iff p v, rfl, rfl⟩

/-- 继续享受奖励扶助取决于过去应享资格，不能用是否已领取替代。 -/
@[legal_model] def continued : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "4"
       "在国家提倡一对夫妻生育一个子女期间，按照规定应当享受计划生育家庭老年人奖励扶助的，继续享受相关奖励扶助"
     methods := [.literal]
     conclusion := "以在该政策期间依规定应享为条件，不另加已领取或获证的独立门槛。"
     scopeNote := "仅核延续资格，不决定优先照顾的方式。"
     externalFacts := ["所查期间是否在提倡一孩时期、当时依规定是否应享老年人奖励扶助。"] },
   fun period entitled => period.and entitled⟩

theorem continued_independent (p e : FactStatus) :
    (continued.expected p e = .established ↔ p = .established ∧ e = .established) ∧
    continued.expected .established .undetermined = .undetermined ∧
    reward.expected .undetermined .established = .undetermined :=
  ⟨FactStatus.and_eq_established_iff p e, rfl, rfl⟩

/-- 第32条两个事件分开记录，避免将死亡和伤残读成必须同时发生。 -/
@[legal_model, legal_non_action] inductive Loss where
  | accidentalDisability | death
  deriving DecidableEq, Repr

@[legal_model] def losses : LegalModel (List Loss) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 32 "1" "独生子女发生意外伤残、死亡的"
     methods := [.literal]
     conclusion := "列出伤残和死亡两个事件，死亡是否也受意外限定另作比较。"
     scopeNote := "只列事件，不推定符合扶助规定。" },
   [.accidentalDisability, .death]⟩

@[legal_model] def lossTerms : LegalModel.EnumerationMapping losses :=
  { entries := [("意外伤残", [.accidentalDisability]), ("死亡", [.death])] }

/-- true 表示试读为死亡也须意外，false 表示仅修饰伤残。 -/
@[legal_model] def aid : LegalModel
    (Bool → FactStatus → (Loss → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 32 "1"
       "获得《独生子女父母光荣证》的夫妻，独生子女发生意外伤残、死亡的，按照规定获得扶助。"
     methods := [.literal]
     conclusion := "获证与适用规定共同约束扶助，比较意外一词的两种修饰范围。"
     scopeNote := "仅为文义敏感性检验，不宣称有权解释冲突。"
     externalFacts := ["获证、独生子女各事件、死亡原因是否意外、其他扶助条件。"] },
   fun restrictDeath cert event accidental eligible =>
     let death := if restrictDeath then (event .death).and accidental else event .death
     (cert.and eligible).and ((event .accidentalDisability).or death)⟩

theorem death_difference (c e : FactStatus) :
    let loss : Loss → FactStatus := fun l => if l = .death then .established else .negated
    (aid.expected false c loss .negated e = .established ∧
     aid.expected true c loss .negated e = .negated) ↔
       c = .established ∧ e = .established := by
  cases c <;> cases e <;> decide

theorem disability_suffices (r : Bool) (cause : FactStatus) (events : Loss → FactStatus)
    (h : events .accidentalDisability = .established) :
    aid.expected r .established events cause .established = .established := by
  cases r <;> simp [aid, h] <;> rfl

/-- 第41条第二款按个人核查直接责任，不以全体雇员代替列明人员。 -/
@[legal_model, legal_non_action] inductive Responsible where
  | supervisor | otherDirect
  deriving DecidableEq, Repr

@[legal_model] def persons : LegalModel (List Responsible) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 41 "2"
       "其直接负责的主管人员和其他直接责任人员"
     methods := [.literal]
     conclusion := "区分直接负责的主管人员和其余直接责任人员。"
     scopeNote := "任职本身不足以确认直接责任。" },
   [.supervisor, .otherDirect]⟩

@[legal_model] def personTerms : LegalModel.EnumerationMapping persons :=
  { entries := [("直接负责的主管人员", [.supervisor]), ("其他直接责任人员", [.otherDirect])] }

@[legal_model] def lifetime : LegalModel
    (FactStatus → FactStatus → (Responsible → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 41 "2"
       "托育机构有虐待婴幼儿行为的，其直接负责的主管人员和其他直接责任人员终身不得从事婴幼儿照护服务；"
     methods := [.literal]
     conclusion := "机构虐待事实和本人直接责任共同触发终身禁业。两类互斥身份同时报真时需复核。"
     scopeNote := "仅核婴幼儿照护禁业，不以刑事定罪、未备案或拒不改正为条件。"
     externalFacts := ["托育机构身份、虐待婴幼儿事实和同一人对同一行为的责任类别。"] },
   fun institution abuse role =>
     if institution ≠ .established ∨
        (role .supervisor = .established ∧ role .otherDirect = .established) then .undetermined
     else abuse.and ((role .supervisor).or (role .otherDirect))⟩

theorem ban_iff (i a : FactStatus) (r : Responsible → FactStatus) :
    lifetime.expected i a r = .established ↔
      i = .established ∧ a = .established ∧
      ((r .supervisor = .established ∧ r .otherDirect ≠ .established) ∨
       (r .otherDirect = .established ∧ r .supervisor ≠ .established)) := by
  unfold lifetime
  dsimp
  split
  · grind
  · rw [FactStatus.and_eq_established_iff, either]
    grind

theorem ban_pending (i a : FactStatus) (r : Responsible → FactStatus)
    (h : i ≠ .established ∨ (r .supervisor = .established ∧ r .otherDirect = .established)) :
    lifetime.expected i a r = .undetermined := by simp [lifetime, h]

/-- 即使两项履行均获确认，也须另查虐待与责任。 -/
theorem filing_no_immunity (r : Responsible → FactStatus)
    (h : r .supervisor = .negated) (d : r .otherDirect = .established) :
    nursery.expected .established .established .established .established =
      (.established, .established) ∧
    lifetime.expected .established .established r = .established :=
  ⟨rfl, (ban_iff _ _ _).mpr ⟨rfl, rfl, .inr ⟨d, by simp [h]⟩⟩⟩

/-- 第46条只判断可依法寻求救济的共同前提。 -/
@[legal_model, legal_non_action] inductive Applicant where
  | citizen | legalPerson | otherOrganization
  deriving DecidableEq, Repr

@[legal_model] def applicants : LegalModel (List Applicant) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 46 "1" "公民、法人或者其他组织"
     methods := [.literal]
     conclusion := "列举三类可主张自身权益的主体。"
     scopeNote := "不处理代理。" },
   [.citizen, .legalPerson, .otherOrganization]⟩

@[legal_model] def applicantTerms : LegalModel.EnumerationMapping applicants :=
  { entries := [("公民", [.citizen]), ("法人", [.legalPerson]), ("其他组织", [.otherOrganization])] }

@[legal_model] def remedy : LegalModel
    (Option Applicant → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 46 "1"
       "公民、法人或者其他组织认为行政机关在实施计划生育管理过程中侵犯其合法权益，可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal]
     conclusion := "核对主张所指的管理情境与自身权益受侵害的认识，不要求已裁判确认侵权。"
     scopeNote := "只查申请复议或提起诉讼的共同依据，不决定受理、先后顺序或胜诉。"
     externalFacts := ["未核定为列明主体用 none，主张是否针对行政机关实施计划生育管理、是否认为自身合法权益受侵害。"] },
   fun who management own => match who with
     | none => .undetermined
     | some person => if person ∈ applicants.expected then management.and own else .undetermined⟩

theorem remedy_iff (who : Option Applicant) (m o : FactStatus) :
    remedy.expected who m o = .established ↔
      who ≠ none ∧ m = .established ∧ o = .established := by
  cases who with
  | none => simp [remedy]
  | some p => cases p <;> simp [remedy, applicants, FactStatus.and_eq_established_iff]

theorem applicant_unknown (m o : FactStatus) :
    remedy.expected none m o = .undetermined := rfl

example : request.expected .established .negated .undetermined = .undetermined := rfl
example : lifetime.expected .established .established (fun _ => .undetermined) = .undetermined := rfl
example : remedy.expected (some .otherOrganization) .established .undetermined = .undetermined := rfl

-- 复核同文异款、主辅引文和责任条款的定位。仅检验计算值不能发现错引。
example :
    [ordinary.reading.source, furtherMakers.reading.source, minorityMakers.reading.source,
     request.reading.source, freeService.reading.source, nursery.reading.source,
     issue.reading.source, reward.reading.source, employer.reading.source, continued.reading.source,
     losses.reading.source, aid.reading.source, persons.reading.source, lifetime.reading.source,
     applicants.reading.source, remedy.reading.source].map
        (fun s => (s.provision.article, s.provision.paragraph)) =
    [(18,"1"), (18,"2"), (18,"3"), (18,"4"), (21,"1"), (28,"3"),
     (31,"1"), (31,"2"), (31,"3"), (31,"4"), (32,"1"), (32,"1"),
     (41,"2"), (41,"2"), (46,"1"), (46,"1")] := rfl

example : request.reading.supporting.map (fun s => s.source.provision) =
    [furtherMakers.reading.source.provision] := rfl

example (org : OrgType) :
    furtherRefs.referent org = some (.organizationType org) ∧
    minorityRefs.referent org = some (.organizationType org) := ⟨rfl, rfl⟩

end CnLaw.Semantics.Administrative.PopulationPlanningServices.FamilySupport

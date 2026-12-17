import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》家庭参与和指导服务
2021-10-23 通过，2022-01-01 施行。第19、21、29、31、34、36、42条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5e7f62e58b53493da4a434e840eef947.html

先查家庭一侧的参与和定期了解，再查指导机构、法院、设立人和学校。
每次核一个主体、一项活动或一个家庭。身份不符、证据矛盾或无从核实的身份
不作个案结论。每项否定只针对所问的条件，不推断免责。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.Duties
open CnLaw CnLaw.Organization

/-- 只在所查主体已核实时评价；事实冲突由取证端标为未定。 -/
@[legal_model] def forSubject (identity result : FactStatus) : FactStatus :=
  if identity = .established then result else .undetermined

/-- 第19条配合对象。第42条另按本条主体范围筛选。 -/
@[legal_model, legal_non_action] inductive Partner where
  | school | kindergarten | infantCare | community
  deriving DecidableEq

@[legal_model] def partners : LegalModel (List Partner) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 19, "1"⟩,
        "中小学校、幼儿园、婴幼儿照护服务机构、社区"⟩
     methods := [.literal]
     conclusion := "逐个核对父母或其他监护人应密切配合的对象。"
     scopeNote := "仅列第19条对象，不赋予其学校职责。" },
   [.school, .kindergarten, .infantCare, .community]⟩

@[legal_model] def partnerTerms : LegalModel.EnumerationMapping partners :=
  { entries := [("中小学校", [.school]), ("幼儿园", [.kindergarten]),
      ("婴幼儿照护服务机构", [.infantCare]), ("社区", [.community])] }

/-- 分别问密切配合是否已履行，以及是否有应积极参加的活动。 -/
@[legal_model] def participation :
    LegalModel (FactStatus → Option Partner → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 19, "1"⟩,
        "未成年人的父母或者其他监护人应当与中小学校、幼儿园、婴幼儿照护服务机构、社区密切配合，积极参加其提供的公益性家庭教育指导和实践活动，共同促进未成年人健康成长。"⟩
     methods := [.literal]
     conclusion := "密切配合与积极参加分开。参加对象须由所查单位或社区提供且具有公益性。"
     scopeNote := "每次查一项家庭教育指导或实践活动。不以活动存在作为密切配合的前提。"
     externalFacts := ["未成年人的父母或其他监护人身份、已核实的配合对象、密切配合、提供活动及公益性质。"] },
   fun guardian partner cooperation offered publicBenefit =>
     match partner with
     | some p =>
       if p ∈ partners.expected then
         (forSubject guardian cooperation, forSubject guardian (offered.and publicBenefit))
       else (.undetermined, .undetermined)
     | none => (.undetermined, .undetermined)⟩

theorem participation_iff (g c o b : FactStatus) (p : Partner) :
    (participation.expected g (some p) c o b).2 = .established ↔
      g = .established ∧ o = .established ∧ b = .established := by
  cases p <;> cases g <;>
    simp [participation, partners, forSubject, FactStatus.and_eq_established_iff]

theorem community_no_offer (c b : FactStatus) :
    participation.expected .established (some .community) c .negated b = (c, .negated) := rfl

/-- 第21条将原有照护模型中的定期了解细分为三个方面。 -/
@[legal_model, legal_non_action] inductive Aspect where
  | studies | dailyLife | mentalState
  deriving DecidableEq

@[legal_model] def aspects : LegalModel (List Aspect) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 21, "1"⟩,
        "学习、生活情况和心理状况"⟩
     methods := [.literal]
     conclusion := "学习与生活共用情况一词，心理状况单列。"
     scopeNote := "只列定期了解的内容。" },
   [.studies, .dailyLife, .mentalState]⟩

@[legal_model] def aspectTerms : LegalModel.EnumerationMapping aspects :=
  { entries := [("学习", [.studies]), ("生活情况", [.dailyLife]), ("心理状况", [.mentalState])] }

/-- 第一项为依法委托触发，第二项为触发且定期了解有缺项。 -/
@[legal_model] def inquiry :
    LegalModel (FactStatus → FactStatus → (Aspect → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 21, "1"⟩,
        "未成年人的父母或者其他监护人依法委托他人代为照护未成年人的，应当与被委托人、未成年人保持联系，定期了解未成年人学习、生活情况和心理状况，与被委托人共同履行家庭教育责任。"⟩
     methods := [.literal]
     conclusion := "依法委托后须定期了解全部三个方面。任一项确定未做到即可识别缺项。"
     scopeNote := "未设固定周期。联系双方、共同履责由既有照护模型另查。"
     externalFacts := ["未成年人的父母或其他监护人身份、依法委托他人代为照护、各方面是否定期了解。"] },
   fun guardian lawful regular =>
     (forSubject guardian lawful,
      forSubject guardian (lawful.and (FactStatus.all (aspects.expected.map regular)).not))⟩

theorem inquiry_complete_iff (r : Aspect → FactStatus) :
    (inquiry.expected .established .established r).2 = .negated ↔
      ∀ a, r a = .established := by
  have h (x : FactStatus) : x.not = .negated ↔ x = .established := by cases x <;> decide
  simp only [inquiry, forSubject, ite_true, FactStatus.established_and, h,
    FactStatus.all_eq_established_iff, List.forall_mem_map]
  exact ⟨fun f a => f a (by cases a <;> decide), fun f a _ => f a⟩

theorem inquiry_trigger_iff (g l : FactStatus) (r : Aspect → FactStatus) :
    (inquiry.expected g l r).1 = .established ↔
      g = .established ∧ l = .established := by
  cases g <;> simp [inquiry, forSubject]

theorem mental_state_gap (s d : FactStatus) :
    (inquiry.expected .established .established (fun
      | .studies => s | .dailyLife => d | .mentalState => .negated)).2 = .established := by
  cases s <;> cases d <;> rfl

example : inquiry.expected .established .established
    (fun a => if a = .mentalState then .undetermined else .established) =
      (.established, .undetermined) := rfl

/-! 第29条两款的事实基础分别核定。各返回义务触发及触发后的履行缺口。 -/
@[legal_model] def timely :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 29, "1"⟩,
        "家庭教育指导机构应当及时向有需求的家庭提供服务。"⟩
     methods := [.literal]
     conclusion := "有需求即须及时服务，不要求家庭另证履责困难。"
     scopeNote := "不自行确定及时的日数。"
     externalFacts := ["指导机构身份、家庭需求、已及时提供服务。"] },
   fun agency need served =>
     (forSubject agency need, forSubject agency (need.and served.not))⟩

@[legal_model] def targeted :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 29, "2"⟩,
        "对于父母或者其他监护人履行家庭教育责任存在一定困难的家庭，家庭教育指导机构应当根据具体情况，与相关部门协作配合，提供有针对性的服务。"⟩
     methods := [.literal]
     conclusion := "履责存在一定困难时按具体情况协作并提供针对性服务，不附加提出申请的条件。"
     scopeNote := "只核本款两方面是否均做到。"
     externalFacts := ["指导机构身份、父母或其他监护人履责困难、结合具体情况与相关部门协作及提供针对性服务。"] },
   fun agency difficulty coordination tailored =>
     (forSubject agency difficulty,
      forSubject agency (difficulty.and (coordination.and tailored).not))⟩

theorem timely_without_targeted (t c s : FactStatus) :
    timely.expected .established .established t = (.established, t.not) ∧
    targeted.expected .established .negated c s = (.negated, .negated) := by
  cases t <;> exact ⟨rfl, rfl⟩

theorem timely_gap_iff (a n t : FactStatus) :
    (timely.expected a n t).2 = .established ↔
      a = .established ∧ n = .established ∧ t = .negated := by
  cases a <;> cases n <;> cases t <;> decide

theorem targeted_gap_iff (d c s : FactStatus) :
    (targeted.expected .established d c s).2 = .established ↔
      d = .established ∧ (c = .negated ∨ s = .negated) := by
  cases d <;> cases c <;> cases s <;> decide

/-- 只判断第31条禁令是否命中，不推断任何罚则。 -/
@[legal_model] def training :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 31, "1"⟩,
        "家庭教育指导机构开展家庭教育指导服务活动，不得组织或者变相组织营利性教育培训。"⟩
     methods := [.literal]
     conclusion := "开展指导服务活动时，直接组织和变相组织任一方式均受禁令约束，培训须属营利性。"
     scopeNote := "限家庭教育指导机构。不从收费直接推定营利性。"
     externalFacts := ["指导机构身份、开展指导服务活动、教育培训的营利性、直接组织及变相组织事实。"] },
   fun agency guidance profit direct disguised =>
     forSubject agency (guidance.and (profit.and (direct.or disguised)))⟩

theorem training_iff (a g p x y : FactStatus) :
    training.expected a g p x y = .established ↔
      a = .established ∧ g = .established ∧ p = .established ∧
        (x = .established ∨ y = .established) := by
  have h (u v : FactStatus) : u.or v = .established ↔
      u = .established ∨ v = .established := by cases u <;> cases v <;> decide
  cases a <;> simp [training, forSubject, FactStatus.and_eq_established_iff, h]

theorem disguised_only (p : FactStatus) :
    training.expected .established .established p .negated .established = p := by
  cases p <;> rfl

theorem agency_unverified (a g p x y : FactStatus) (ha : a ≠ .established) :
    training.expected a g p x y = .undetermined ∧
    timely.expected a g x = (.undetermined, .undetermined) ∧
    targeted.expected a g x y = (.undetermined, .undetermined) := by
  simp [training, timely, targeted, forSubject, ha]

/-- 离婚案件审理中的法院指导义务及对夫妻双方提供指导的缺口。 -/
@[legal_model] def divorce :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 34, "1"⟩,
        "人民法院在审理离婚案件时，应当对有未成年子女的夫妻双方提供家庭教育指导。"⟩
     methods := [.literal]
     conclusion := "审理离婚案件且夫妻有未成年子女即须向双方提供指导，无须先判决离婚。"
     scopeNote := "不以哪一方实际照护或提出请求为条件。"
     externalFacts := ["人民法院身份、审理离婚案件、有未成年子女、分别向夫妻双方提供指导。"] },
   fun court hearing minor first second =>
     let duty := hearing.and minor
     (forSubject court duty, forSubject court (duty.and (first.and second).not))⟩

theorem divorce_duty_iff (a h m x y : FactStatus) :
    (divorce.expected a h m x y).1 = .established ↔
      a = .established ∧ h = .established ∧ m = .established := by
  cases a <;> simp [divorce, forSubject, FactStatus.and_eq_established_iff]

theorem both_spouses_iff (x y : FactStatus) :
    (divorce.expected .established .established .established x y).2 = .negated ↔
      x = .established ∧ y = .established := by
  cases x <;> cases y <;> decide

/-- 第36条第一款列举的设立人。 -/
@[legal_model, legal_non_action] inductive Founder where
  | individual | legalPerson | unincorporated
  deriving DecidableEq

@[legal_model] def founders : LegalModel (List Founder) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 36, "1"⟩,
        "自然人、法人和非法人组织"⟩
     methods := [.literal]
     conclusion := "三类设立人各自可以适用本款。"
     scopeNote := "只列设立人，不推定已完成设立手续。" },
   [.individual, .legalPerson, .unincorporated]⟩

@[legal_model] def founderTerms : LegalModel.EnumerationMapping founders :=
  { entries := [("自然人", [.individual]), ("法人", [.legalPerson]), ("非法人组织", [.unincorporated])] }

@[legal_model] def formation : LegalModel (Option Founder → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 36, "1"⟩,
        "自然人、法人和非法人组织可以依法设立非营利性家庭教育服务机构。"⟩
     methods := [.literal]
     conclusion := "本款许可范围要求列名主体、依法设立和非营利性同时成立。"
     scopeNote := "限拟设家庭教育服务机构。未获本款支持不能推出一概禁止，也不取得指导机构身份。"
     externalFacts := ["设立人身份、其他法定设立要求是否满足、拟设机构非营利性质。"] },
   fun founder lawful nonprofit =>
     match founder with
     | some f => if f ∈ founders.expected then lawful.and nonprofit else .undetermined
     | none => .undetermined⟩

theorem formation_iff (f : Option Founder) (l n : FactStatus) :
    formation.expected f l n = .established ↔
      f ≠ none ∧ l = .established ∧ n = .established := by
  cases f with
  | none => simp [formation]
  | some f => cases f <;> simp [formation, founders, FactStatus.and_eq_established_iff]

example (f : Founder) (g p x y : FactStatus) :
    formation.expected (some f) .established .established = .established ∧
    training.expected .undetermined g p x y = .undetermined := by
  cases f <;> exact ⟨rfl, rfl⟩

@[legal_model] def schools : LegalModel (List Partner) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 42, "1"⟩,
        "中小学校、幼儿园"⟩
     methods := [.literal]
     conclusion := "仅取本条列明的两类教育机构。"
     scopeNote := "第19条中的社区和婴幼儿照护服务机构不因此成为本条学校。" },
   [.school, .kindergarten]⟩

@[legal_model] def schoolTerms : LegalModel.EnumerationMapping schools :=
  { entries := [("中小学校", [.school]), ("幼儿园", [.kindergarten])] }

/-- 第一项判断支持义务，第二项判断触发后有无在指导下提供支持的缺口。 -/
@[legal_model] def support :
    LegalModel (Option Partner → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 42, "1"⟩,
        "具备条件的中小学校、幼儿园应当在教育行政部门的指导下，为家庭教育指导服务站点开展公益性家庭教育指导服务活动提供支持。"⟩
     methods := [.literal]
     conclusion := "具备条件的校、园对站点的公益性指导服务活动负支持义务。在教育行政部门指导下是履行方式。"
     scopeNote := "未查明行政指导时不据此免除支持义务，也不判断未落实的归责。"
     externalFacts := ["中小学校或幼儿园身份、具备条件、服务站点开展家庭教育指导服务活动、公益性、教育行政部门的指导及实际支持。"] },
   fun partner capable station publicBenefit guided supplied =>
     match partner with
     | some p =>
       if p ∈ schools.expected then
         let duty := capable.and (station.and publicBenefit)
         (duty, duty.and (guided.and supplied).not)
       else (.undetermined, .undetermined)
     | none => (.undetermined, .undetermined)⟩

theorem support_iff (p : Partner) (c s b g x : FactStatus) :
    (support.expected (some p) c s b g x).1 = .established ↔
      (p = .school ∨ p = .kindergarten) ∧ c = .established ∧
        s = .established ∧ b = .established := by
  cases p <;> simp [support, schools, FactStatus.and_eq_established_iff]

theorem support_gap_iff (p : Partner) (hp : p = .school ∨ p = .kindergarten)
    (g x : FactStatus) :
    (support.expected (some p) .established .established .established g x).2 =
      .established ↔ g = .negated ∨ x = .negated := by
  rcases hp with rfl | rfl <;> cases g <;> cases x <;> decide

theorem guidance_pending (p : Partner) (hp : p = .school ∨ p = .kindergarten) :
    support.expected (some p) .established .established .established
      .undetermined .established = (.established, .undetermined) := by
  rcases hp with rfl | rfl <;> rfl

theorem community_distinction (c s b g x : FactStatus) :
    (participation.expected .established (some .community) c .established .established).2 =
      .established ∧
    support.expected (some .community) c s b g x = (.undetermined, .undetermined) := ⟨rfl, rfl⟩

theorem missing_identity (a b c d e : FactStatus) :
    participation.expected a none b c d = (.undetermined, .undetermined) ∧
    formation.expected none a b = .undetermined ∧
    support.expected none a b c d e = (.undetermined, .undetermined) := ⟨rfl, rfl, rfl⟩

-- 防止相邻条款错引，尤其是同一对象在第19、42条中的不同角色和第29条的两款。
example :
    [partners.reading.source, participation.reading.source, aspects.reading.source,
     inquiry.reading.source, timely.reading.source, targeted.reading.source,
     training.reading.source, divorce.reading.source, founders.reading.source,
     formation.reading.source, schools.reading.source, support.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(19, "1"), (19, "1"), (21, "1"), (21, "1"), (29, "1"), (29, "2"),
     (31, "1"), (34, "1"), (36, "1"), (36, "1"), (42, "1"), (42, "1")] := rfl

end CnLaw.Semantics.Social.FamilyEducation.Duties

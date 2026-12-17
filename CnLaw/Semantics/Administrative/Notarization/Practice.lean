import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公证法》机构设立、任职与办证限制
2017 年修正，2018-01-01 施行。第 8、18–20、23(1.1)、24(1.2)、25、31 条。
https://sfj.beijing.gov.cn/sfj/zwgk/2024zcwj/744120751/fl91/744123068/index.html

先核人员数量和个人资格，再查在职限制、申请地点和不予办理事由。
人数、周岁和已满整年数均由外部核定，未知或证据矛盾用 none 或未定。
不推断任免完成、受理或实际出证。第 30 条计时另见 Issuance。
-/

namespace CnLaw.Semantics.Notarization.Practice
open CnLaw CnLaw.Organization

@[legal_auxiliary "将可缺失的自然数比较提升到三值事实，不指定单位和门槛。"]
def atLeast (k : Nat) (n : Option Nat) : FactStatus :=
  match n with
  | none => .undetermined
  | some v => .ofBool (decide (k ≤ v))

@[legal_auxiliary "通用数值比较的肯定条件。"]
private theorem minimum_iff (k : Nat) (n : Option Nat) :
    atLeast k n = .established ↔ ∃ v, n = some v ∧ k ≤ v := by
  cases n with
  | none => simp [atLeast]
  | some v => by_cases h : k ≤ v <;> simp [atLeast, h, FactStatus.ofBool]

@[legal_auxiliary "三值析取的通用肯定条件。"]
private theorem either_iff (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_model] def office :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 8 "1"
        "设立公证机构，应当具备下列条件："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 8 "1.1"
        "（一）有自己的名称；", .relatedProvision, "自有名称。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 8 "1.2"
        "（二）有固定的场所；", .relatedProvision, "固定场所。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 8 "1.3"
        "（三）有二名以上公证员；", .relatedProvision, "人数含本数。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 8 "1.4"
        "（四）有开展公证业务所必需的资金。", .relatedProvision, "必要资金。"⟩]
     conclusion := "四项须齐备，二名即达人数要求。"
     scopeNote := "仅核设立条件，未判断规划、批准与发证。"
     externalFacts := ["名称、场所、公证员人数及资金是否足以开展业务。"] },
   fun name site count funds => name.and (site.and ((atLeast 2 count).and funds))⟩

@[legal_model, legal_non_action] inductive OfficeCondition where
  | name | site | staff | funds
  deriving DecidableEq, Repr

@[legal_model] def officeItems : LegalModel (List OfficeCondition) :=
  ⟨office.reading, [.name, .site, .staff, .funds]⟩

@[legal_model] def officeTerms : LegalModel.EnumerationMapping officeItems :=
  { entries := [
      ("有自己的名称", [.name]),
      ("有固定的场所", [.site]),
      ("有二名以上公证员", [.staff]),
      ("有开展公证业务所必需的资金", [.funds])] }

theorem office_iff (n s f : FactStatus) (c : Option Nat) :
    office.expected n s c f = .established ↔
      n = .established ∧ s = .established ∧ (∃ v, c = some v ∧ 2 ≤ v) ∧ f = .established := by
  simp only [office, FactStatus.and_eq_established_iff, minimum_iff]

/-- 同一人的国籍、周岁及第（三）项合并品行判断。 -/
@[legal_model] structure Basics where
  citizen : FactStatus
  age : Option Nat
  conduct : FactStatus

@[legal_model] def common (b : Basics) : FactStatus :=
  b.citizen.and (b.conduct.and (match b.age with
    | none => .undetermined
    | some a => .ofBool (decide (25 ≤ a ∧ a ≤ 65))))

/-- 两类实习均须考核合格。年数分别为机构实习、其他法律职业经历。 -/
@[legal_model] def ordinary :
    LegalModel (Basics → FactStatus → Option Nat → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 18 "1"
        "担任公证员，应当具备下列条件："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 18 "1.1"
        "（一）具有中华人民共和国国籍；", .relatedProvision, "国籍。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 18 "1.2"
        "（二）年龄二十五周岁以上六十五周岁以下；", .relatedProvision, "上下限含本数。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 18 "1.3"
        "（三）公道正派，遵纪守法，品行良好；", .relatedProvision, "合核三项品行要求。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 18 "1.4"
        "（四）通过国家统一法律职业资格考试取得法律职业资格；", .relatedProvision, "考试取得资格。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 18 "1.5"
        "（五）在公证机构实习二年以上或者具有三年以上其他法律职业经历并在公证机构实习一年以上，经考核合格。", .relatedProvision, "实习年限与考核。"⟩]
     conclusion := "除考试取得资格外还须核实实习与考核，三年以上其他法律职业经历仅缩短实习要求。"
     scopeNote := "仅第十八条通常路径，不据此排除第十九条。"
     externalFacts := ["基本条件、考试资格、已满实习和其他法律职业年数、实习考核。"] },
   fun b exam training other passed => (common b).and (exam.and (passed.and
     ((atLeast 2 training).or ((atLeast 3 other).and (atLeast 1 training)))))⟩

@[legal_model, legal_non_action] inductive EntryCondition where
  | citizenship | age | conduct | exam | training
  deriving DecidableEq, Repr

@[legal_model] def ordinaryItems : LegalModel (List EntryCondition) :=
  ⟨ordinary.reading, [.citizenship, .age, .conduct, .exam, .training]⟩

@[legal_model] def ordinaryTerms : LegalModel.EnumerationMapping ordinaryItems :=
  { entries := [
      ("具有中华人民共和国国籍", [.citizenship]),
      ("年龄二十五周岁以上六十五周岁以下", [.age]),
      ("公道正派，遵纪守法，品行良好", [.conduct]),
      ("通过国家统一法律职业资格考试取得法律职业资格", [.exam]),
      ("在公证机构实习二年以上或者具有三年以上其他法律职业经历并在公证机构实习一年以上，经考核合格", [.training])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

theorem common_iff (c p : FactStatus) (age : Option Nat) :
    common ⟨c, age, p⟩ = .established ↔
      c = .established ∧ p = .established ∧ ∃ a, age = some a ∧ 25 ≤ a ∧ a ≤ 65 := by
  cases age with
  | none => simp [common, FactStatus.and_eq_established_iff]
  | some a =>
    by_cases h : 25 ≤ a ∧ a ≤ 65 <;>
      simp [common, FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem ordinary_iff (b : Basics) (e p : FactStatus) (t o : Option Nat) :
    ordinary.expected b e t o p = .established ↔
      common b = .established ∧ e = .established ∧ p = .established ∧
      ((∃ v, t = some v ∧ 2 ≤ v) ∨
       (∃ v, o = some v ∧ 3 ≤ v) ∧ (∃ v, t = some v ∧ 1 ≤ v)) := by
  simp only [ordinary, FactStatus.and_eq_established_iff, either_iff, minimum_iff]

theorem training_unknown (b : Basics) (h : common b = .established) (o : Option Nat) :
    ordinary.expected b .established none o .established = .undetermined ∧
    ordinary.expected b .established (some 1) none .established = .undetermined ∧
    ordinary.expected b .established (some 2) none .established = .established := by
  simp only [ordinary, h]
  cases atLeast 3 o <;> decide

/-- 考核任职中的工作年数限审判、检察、法制工作、法律服务。 -/
@[legal_model] structure Career where
  lawTeachingOrResearch : FactStatus
  seniorTitle : FactStatus
  degreeAtLeastBachelor : FactStatus
  civilServantOrLawyer : FactStatus
  qualifyingYears : Option Nat
  leftPost : FactStatus
  assessed : FactStatus

@[legal_model] def special : LegalModel (Basics → Career → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 19 "1"
        "从事法学教学、研究工作，具有高级职称的人员，或者具有本科以上学历，从事审判、检察、法制工作、法律服务满十年的公务员、律师，已经离开原工作岗位，经考核合格的，可以担任公证员。"
     methods := [.literal, .systematic]
     supporting := [⟨ordinary.reading.source, .relatedProvision, "共同条件取第十八条前三项。"⟩,
       ⟨⟨⟨.pending "moj-notary-practice-102" "公证员执业管理办法", "2006-03-14", 8, "1"⟩,
          "符合本办法第七条第(一)项、第(二)项、第(三)项规定，并具备下列条件之一，已经离开原工作岗位的，经考核合格，可以担任公证员："⟩,
          .companionNorm, "司法部令第102号第七条前三项与本法相应条件一致，第八条将三项和离岗考核用于两类人员。"⟩]
     conclusion := "高级职称法学教学研究人员与具备学历、身份及十年经历者择一，两类均查共同条件、离岗与考核。"
     scopeNote := "不移入通常路径的考试及实习条件，不推定已获任命。"
     externalFacts := ["学历、职称、原职业和工作性质、已满年数、离岗与专门考核。"] },
   fun b c => (common b).and (c.leftPost.and (c.assessed.and
     ((c.lawTeachingOrResearch.and c.seniorTitle).or
       (c.degreeAtLeastBachelor.and (c.civilServantOrLawyer.and (atLeast 10 c.qualifyingYears))))))⟩

@[legal_model, legal_non_action] inductive CareerGroup where
  | academic | practitioner
  deriving DecidableEq, Repr

@[legal_model] def specialItems : LegalModel (List CareerGroup) :=
  ⟨special.reading, [.academic, .practitioner]⟩

@[legal_model] def specialTerms : LegalModel.EnumerationMapping specialItems :=
  { entries := [
      ("从事法学教学、研究工作，具有高级职称的人员", [.academic]),
      ("具有本科以上学历，从事审判、检察、法制工作、法律服务满十年的公务员、律师", [.practitioner])] }

theorem special_iff (b : Basics) (c : Career) :
    special.expected b c = .established ↔
      common b = .established ∧ c.leftPost = .established ∧ c.assessed = .established ∧
      (c.lawTeachingOrResearch = .established ∧ c.seniorTitle = .established ∨
       c.degreeAtLeastBachelor = .established ∧ c.civilServantOrLawyer = .established ∧
       ∃ v, c.qualifyingYears = some v ∧ 10 ≤ v) := by
  simp only [special, FactStatus.and_eq_established_iff, either_iff, minimum_iff]

theorem distinct_routes (b : Basics) (h : common b = .established) (t o : Option Nat)
    (p : FactStatus) :
    ordinary.expected b .negated t o p = .negated ∧
    special.expected b ⟨.established, .established, .negated, .negated, none,
      .established, .established⟩ = .established := by
  simp only [ordinary, special, h]
  exact ⟨rfl, rfl⟩

/-- 第十九条第二类人员缺工龄证据时，第一类的资格仍可独立成立。 -/
theorem career_unknown (b : Basics) (hb : common b = .established) (academic : FactStatus) :
    special.expected b ⟨academic, .established, .established, .established, none,
      .established, .established⟩ = .established ↔ academic = .established := by
  simp [special_iff, hb]

/-- 刑罚分别要求因故意犯罪或职务过失犯罪受罚，不能把无关刑罚与犯罪拼接。 -/
@[legal_model] structure History where
  noOrLimitedCapacity : FactStatus
  intentionalPenalty : FactStatus
  dutyNegligencePenalty : FactStatus
  expelled : FactStatus
  notaryRevoked : FactStatus
  lawyerRevoked : FactStatus

@[legal_model] def barred : LegalModel (History → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 20 "1"
        "有下列情形之一的，不得担任公证员："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 20 "1.1"
        "（一）无民事行为能力或者限制民事行为能力的；", .relatedProvision, "行为能力。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 20 "1.2"
        "（二）因故意犯罪或者职务过失犯罪受过刑事处罚的；", .relatedProvision, "刑罚及对应罪由。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 20 "1.3"
        "（三）被开除公职的；", .relatedProvision, "开除公职。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 20 "1.4"
        "（四）被吊销公证员、律师执业证书的。", .relatedProvision, "两种执业证书。"⟩]
     conclusion := "任一禁止事由成立即阻断两条任职路径。"
     scopeNote := "普通过失受罚本身不在第二项内。"
     externalFacts := ["行为能力、刑罚与罪由、开除公职、两类吊证事实。"] },
   fun h => h.noOrLimitedCapacity.or ((h.intentionalPenalty.or h.dutyNegligencePenalty).or
     (h.expelled.or (h.notaryRevoked.or h.lawyerRevoked)))⟩

@[legal_model, legal_non_action] inductive Disqualification where
  | capacity | penalty | expulsion | revocation
  deriving DecidableEq, Repr

@[legal_model] def barredItems : LegalModel (List Disqualification) :=
  ⟨barred.reading, [.capacity, .penalty, .expulsion, .revocation]⟩

@[legal_model] def barredTerms : LegalModel.EnumerationMapping barredItems :=
  { entries := [
      ("无民事行为能力或者限制民事行为能力的", [.capacity]),
      ("因故意犯罪或者职务过失犯罪受过刑事处罚的", [.penalty]),
      ("被开除公职的", [.expulsion]),
      ("被吊销公证员、律师执业证书的", [.revocation])] }

@[legal_model] def entry :
    LegalModel (Basics → FactStatus → Option Nat → Option Nat → FactStatus → Career → History → FactStatus) :=
  ⟨{ source := barred.reading.source
     methods := [.systematic]
     supporting := [⟨ordinary.reading.source, .relatedProvision, "通常任职。"⟩,
       ⟨special.reading.source, .relatedProvision, "考核任职。"⟩]
     conclusion := "积极条件至少一条路径成立，且不得任职的情形均排除。"
     scopeNote := "只查条件，任命程序另核。"
     externalFacts := ["同一申请人在两路径下的资格及禁止事由。"] },
   fun b e t o p c h =>
     ((ordinary.expected b e t o p).or (special.expected b c)).and (barred.expected h).not⟩

theorem entry_iff (b : Basics) (e p : FactStatus) (t o : Option Nat) (c : Career) (h : History) :
    entry.expected b e t o p c h = .established ↔
      (ordinary.expected b e t o p = .established ∨ special.expected b c = .established) ∧
      h.noOrLimitedCapacity = .negated ∧ (h.intentionalPenalty = .negated ∧
      h.dutyNegligencePenalty = .negated) ∧ h.expelled = .negated ∧
      h.notaryRevoked = .negated ∧ h.lawyerRevoked = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [entry, FactStatus.and_eq_established_iff, either_iff, hn, barred,
    FactStatus.or_eq_negated_iff]

/-- 同时执业的机构数与设立所需公证员人数是相反方向的计数。 -/
@[legal_model] def multiple : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.1"
        "（一）同时在二个以上公证机构执业；"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1"
        "公证员不得有下列行为：", .relatedProvision, "主体限公证员。"⟩]
     conclusion := "同时执业达到两家即触及禁令。"
     scopeNote := "身份未确立不判断，先后转所不累加。"
     externalFacts := ["公证员身份、同一时点执业机构数。"] },
   fun incumbent n => if incumbent = .established then atLeast 2 n else .undetermined⟩

theorem multiple_iff (i : FactStatus) (n : Option Nat) :
    multiple.expected i n = .established ↔
      i = .established ∧ ∃ v, n = some v ∧ 2 ≤ v := by
  cases i <;> simp [multiple, minimum_iff]

theorem missing_counts (i : FactStatus) :
    multiple.expected i none = .undetermined ∧
    office.expected .established .established none .established = .undetermined := by
  cases i <;> decide

@[legal_model] def removal : LegalModel (FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 24 "1.2"
        "（二）年满六十五周岁或者因健康原因不能继续履行职务的；"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 24 "1"
        "公证员有下列情形之一的，由所在地的司法行政部门报省、自治区、直辖市人民政府司法行政部门提请国务院司法行政部门予以免职：", .relatedProvision, "对在职公证员提请免职。"⟩]
     conclusion := "达到年龄或因健康不能继续履职，任一即可构成本项事由。"
     scopeNote := "未确认在职则待定。只判第二项，不推断免职已经完成。"
     externalFacts := ["在职身份、周岁、健康原因与不能履职的联系。"] },
   fun i age health => if i = .established then (atLeast 65 age).or health else .undetermined⟩

theorem removal_iff (i h : FactStatus) (age : Option Nat) :
    removal.expected i age h = .established ↔
      i = .established ∧ ((∃ a, age = some a ∧ 65 ≤ a) ∨ h = .established) := by
  cases i <;> simp [removal, either_iff, minimum_iff]

/-- 比较两个不同问题的年龄边界，只有在职者才判断免职事由。 -/
theorem age_intersection (a : Option Nat) (i : FactStatus) :
    (common ⟨.established, a, .established⟩ = .established ∧
      removal.expected i a .negated = .established) ↔ i = .established ∧ a = some 65 := by
  rw [common_iff, removal_iff]
  cases a <;> simp <;> grind

theorem outside_office (i : FactStatus) (hi : i ≠ .established) (n a : Option Nat)
    (h : FactStatus) :
    multiple.expected i n = .undetermined ∧ removal.expected i a h = .undetermined := by
  simp [multiple, removal, hi]

theorem missing_age (h : FactStatus) :
    common ⟨.established, none, .established⟩ = .undetermined ∧
    (removal.expected .established none h = .established ↔ h = .established) := by
  cases h <;> decide

@[legal_model, legal_non_action] inductive Link where
  | domicile | residence | act | fact
  deriving DecidableEq, Repr

@[legal_model] def links : LegalModel (List Link) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 25 "1"
        "自然人、法人或者其他组织申请办理公证，可以向住所地、经常居住地、行为地或者事实发生地的公证机构提出。"
     methods := [.literal]
     conclusion := "四种地点任选其一。"
     scopeNote := "限自然人、法人或其他组织申请，未判断机构实际执业区域。"
     externalFacts := ["候选机构所在地与各连接点的关系。"] },
   [.domicile, .residence, .act, .fact]⟩

@[legal_model] def linkTerms : LegalModel.EnumerationMapping links :=
  { entries := [("住所地", [.domicile]), ("经常居住地", [.residence]),
      ("行为地", [.act]), ("事实发生地", [.fact])] }

@[legal_model, legal_non_action] inductive Matter where
  | mandate | declaration | gift | will
  deriving DecidableEq, Repr

@[legal_model] def exceptions : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 25 "2"
        "申请办理涉及不动产的公证，应当向不动产所在地的公证机构提出；申请办理涉及不动产的委托、声明、赠与、遗嘱的公证，可以适用前款规定。"
     methods := [.literal]
     conclusion := "涉及不动产时四类事项仍可选一般地点。"
     scopeNote := "仅第二款列举的例外。"
     externalFacts := ["申请所涉事项的种类。"] },
   [.mandate, .declaration, .gift, .will]⟩

@[legal_model] def exceptionTerms : LegalModel.EnumerationMapping exceptions :=
  { entries := [("委托", [.mandate]), ("声明", [.declaration]),
      ("赠与", [.gift]), ("遗嘱", [.will])] }

/-- 在一般规则与不动产规则之间选择。类别未知时仅保留两种情形一致的结论。 -/
@[legal_model] def venue :
    LegalModel (FactStatus → FactStatus → (Link → FactStatus) → (Matter → FactStatus) → FactStatus) :=
  ⟨{ source := exceptions.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨links.reading.source, .relatedProvision, "例外回指一般地点。"⟩]
     conclusion := "例外增加可选地点，仍保留不动产所在地。"
     scopeNote := "仅第二十五条的地点依据，不判断跨区域通办政策或受理。"
     externalFacts := ["是否涉及不动产、是否在该不动产所在地、四种地点和四类事项逐项匹配。"] },
   fun real situs place kind =>
     let general := (links.expected.map place).foldr FactStatus.or .negated
     let listed := (exceptions.expected.map kind).foldr FactStatus.or .negated
     let specific := situs.or (listed.and general)
     match real with
     | .established => specific
     | .negated => general
     | .undetermined => if specific = general then general else .undetermined⟩

theorem general_iff (s : FactStatus) (p : Link → FactStatus) (k : Matter → FactStatus) :
    venue.expected .negated s p k = .established ↔
      p .domicile = .established ∨ p .residence = .established ∨
      p .act = .established ∨ p .fact = .established := by
  simp [venue, links, either_iff]

theorem property_iff (s : FactStatus) (p : Link → FactStatus) (k : Matter → FactStatus) :
    venue.expected .established s p k = .established ↔ s = .established ∨
      (k .mandate = .established ∨ k .declaration = .established ∨
       k .gift = .established ∨ k .will = .established) ∧
      venue.expected .negated s p k = .established := by
  simp only [venue, either_iff, FactStatus.and_eq_established_iff]
  simp [exceptions, either_iff]

theorem away_from_property (w : FactStatus) :
    venue.expected .established .negated (fun _ => .established)
      (fun m => if m = .will then w else .negated) = w := by
  cases w <;> decide

theorem unresolved_property (p : Link → FactStatus) (k : Matter → FactStatus)
    (s : FactStatus) (h : venue.expected .established s p k ≠ venue.expected .negated s p k) :
    venue.expected .undetermined s p k = .undetermined := by
  simp only [venue] at h ⊢
  simp only [h, ↓reduceIte]

example : venue.expected .undetermined .negated (fun _ => .established)
    (fun _ => .negated) = .undetermined := by decide

/-- 按同一申请核实。无或限制行为能力合为一个事实，监护人代理另查。 -/
@[legal_model] structure Application where
  noOrLimitedCapacity : FactStatus
  guardianApplies : FactStatus
  interested : FactStatus
  technicalAppraisal : FactStatus
  disputed : FactStatus
  fabricated : FactStatus
  concealed : FactStatus
  falseEvidence : FactStatus
  sufficient : FactStatus
  refusedSupplement : FactStatus
  genuine : FactStatus
  lawful : FactStatus
  againstMorals : FactStatus
  refusedPrescribedFee : FactStatus

@[legal_model, legal_non_action] inductive Ground where
  | guardian | interest | appraisal | dispute | deception
  | materials | matter | morals | fee
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1"
        "有下列情形之一的，公证机构不予办理公证："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.1"
        "（一）无民事行为能力人或者限制民事行为能力人没有监护人代理申请办理公证的；", .relatedProvision, "能力与监护代理合查。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.2"
        "（二）当事人与申请公证的事项没有利害关系的；", .relatedProvision, "欠缺利害关系。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.3"
        "（三）申请公证的事项属专业技术鉴定、评估事项的；", .relatedProvision, "专业技术鉴定或评估。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.4"
        "（四）当事人之间对申请公证的事项有争议的；", .relatedProvision, "当事人争议。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.5"
        "（五）当事人虚构、隐瞒事实，或者提供虚假证明材料的；", .relatedProvision, "虚构、隐瞒或虚假材料。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.6"
        "（六）当事人提供的证明材料不充分或者拒绝补充证明材料的；", .relatedProvision, "不足或拒绝补充。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.7"
        "（七）申请公证的事项不真实、不合法的；", .relatedProvision, "真实性或合法性欠缺。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.8"
        "（八）申请公证的事项违背社会公德的；", .relatedProvision, "社会公德。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.9"
        "（九）当事人拒绝按照规定支付公证费的。", .relatedProvision, "拒付规定费用。"⟩]
     conclusion := "九项中任何一项成立即命中本条。"
     scopeNote := "仅核法律列举，不裁断补正时点、终止或实际处理。"
     externalFacts := ["逐项核定同一申请的事实。"] },
   [.guardian, .interest, .appraisal, .dispute, .deception, .materials, .matter, .morals, .fee]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [
      ("无民事行为能力人或者限制民事行为能力人没有监护人代理申请办理公证的", [.guardian]),
      ("当事人与申请公证的事项没有利害关系的", [.interest]),
      ("申请公证的事项属专业技术鉴定、评估事项的", [.appraisal]),
      ("当事人之间对申请公证的事项有争议的", [.dispute]),
      ("当事人虚构、隐瞒事实，或者提供虚假证明材料的", [.deception]),
      ("当事人提供的证明材料不充分或者拒绝补充证明材料的", [.materials]),
      ("申请公证的事项不真实、不合法的", [.matter]),
      ("申请公证的事项违背社会公德的", [.morals]),
      ("当事人拒绝按照规定支付公证费的", [.fee])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def ground (a : Application) : Ground → FactStatus
  | .guardian => a.noOrLimitedCapacity.and a.guardianApplies.not
  | .interest => a.interested.not
  | .appraisal => a.technicalAppraisal
  | .dispute => a.disputed
  | .deception => a.fabricated.or (a.concealed.or a.falseEvidence)
  | .materials => a.sufficient.not.or a.refusedSupplement
  | .matter => a.genuine.not.or a.lawful.not
  | .morals => a.againstMorals
  | .fee => a.refusedPrescribedFee

@[legal_model] def refusal : LegalModel (Application → FactStatus) :=
  ⟨grounds.reading, fun a => (grounds.expected.map (ground a)).foldr FactStatus.or .negated⟩

theorem refusal_iff (a : Application) :
    refusal.expected a = .established ↔
      (a.noOrLimitedCapacity = .established ∧ a.guardianApplies = .negated) ∨
      a.interested = .negated ∨ a.technicalAppraisal = .established ∨
      a.disputed = .established ∨ a.fabricated = .established ∨ a.concealed = .established ∨
      a.falseEvidence = .established ∨ a.sufficient = .negated ∨
      a.refusedSupplement = .established ∨ a.genuine = .negated ∨ a.lawful = .negated ∨
      a.againstMorals = .established ∨ a.refusedPrescribedFee = .established := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [refusal, grounds, ground, either_iff, FactStatus.and_eq_established_iff, hn, or_assoc]

/-- 其余八项均排除，未拒绝补充时，材料充分与否仍须单独查明。 -/
theorem evidence_pending (s : FactStatus) :
    refusal.expected ⟨.negated, .undetermined, .established, .negated, .negated,
      .negated, .negated, .negated, s, .negated, .established, .established,
      .negated, .negated⟩ = s.not := by
  cases s <;> decide

example (a : Application) (h : a.refusedPrescribedFee = .established) :
    refusal.expected a = .established := by simp [refusal_iff, h]

-- 防止主条或分项在调整引用时串到相邻条文，包括配套规章第八条。
example :
    [office.reading, ordinary.reading, special.reading, barred.reading,
     multiple.reading, removal.reading, links.reading, exceptions.reading, grounds.reading].map
      (fun r => (r.source.provision.article, r.supporting.map (·.source.provision.article))) =
    [(8, [8, 8, 8, 8]), (18, [18, 18, 18, 18, 18]), (19, [18, 8]), (20, [20, 20, 20, 20]),
     (23, [23]), (24, [24]), (25, []), (25, []), (31, [31, 31, 31, 31, 31, 31, 31, 31, 31])] := by
  rfl

end CnLaw.Semantics.Notarization.Practice

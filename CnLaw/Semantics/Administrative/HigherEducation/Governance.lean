import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国高等教育法》高校办学与校内分工
2018-12-29 第二次修正并施行。核对文本
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201901/t20190117_780649.html

第17条区分基本年限与调整。第39、41、42条区分党委、校长和学术委员会的任务。
第47、48、51条分别查教师职务条件、聘任手续和考核依据。
以本法适用的高校为对象，未核实或证据冲突的单项事实记为未定。
-/

namespace CnLaw.Semantics.HigherEducation.Governance
open CnLaw CnLaw.Organization

/-- 专科、本科、硕士研究生、博士研究生。 -/
@[legal_model, legal_non_action] inductive Program where
  | junior | bachelor | master | doctoral
  deriving DecidableEq, Repr

/-- 每项带基本年限下限、上限，单位为年。 -/
@[legal_model] def bands : LegalModel (List (Program × Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 17, "1"⟩,
        "专科教育的基本修业年限为二至三年，本科教育的基本修业年限为四至五年，硕士研究生教育的基本修业年限为二至三年，博士研究生教育的基本修业年限为三至四年。"⟩
     methods := [.literal]
     conclusion := "按教育层次配对上下限，至包括两端。"
     scopeNote := "只列基本区间，不直接限制学生实际在校时间。" },
   [(.junior, 2, 3), (.bachelor, 4, 5), (.master, 2, 3), (.doctoral, 3, 4)]⟩

@[legal_model] def bandTerms : LegalModel.EnumerationMapping bands :=
  { entries := [("专科教育的基本修业年限为二至三年", [(.junior, 2, 3)]),
                ("本科教育的基本修业年限为四至五年", [(.bachelor, 4, 5)]),
                ("硕士研究生教育的基本修业年限为二至三年", [(.master, 2, 3)]),
                ("博士研究生教育的基本修业年限为三至四年", [(.doctoral, 3, 4)])] }

/-- 分子、分母给出精确年数。缺值或分母为零无法比较。 -/
@[legal_model] def inBand : LegalModel (Option Program → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := bands.reading.source
     methods := [.literal]
     conclusion := "同乘正分母后核对所属层次的两个端点，保留非整数年。"
     scopeNote := "只查是否在基本区间内，不判断调整是否合法。"
     externalFacts := ["教育层次及以年计的待查时长。"] },
   fun p duration => match p, duration with
   | some level, some (n, d+1) =>
     FactStatus.ofBool (bands.expected.any fun (l, lo, hi) =>
       decide (level = l ∧ lo * (d+1) ≤ n ∧ n ≤ hi * (d+1)))
   | _, _ => .undetermined⟩

example : inBand.expected (some .doctoral) (some (7,2)) = .established ∧
    inBand.expected (some .master) (some (7,2)) = .negated := by decide

theorem missing_duration (p : Option Program) (n : Nat) (t : Option (Nat × Nat)) :
    inBand.expected p none = .undetermined ∧
    inBand.expected p (some (n, 0)) = .undetermined ∧
    inBand.expected none t = .undetermined := by cases p <;> exact ⟨rfl, rfl, rfl⟩

/-- 独立列出四档预期，涵盖任意精度的两端内外。 -/
theorem exact_ranges (n d : Nat) :
    let k := d+1
    let fits := fun p => inBand.expected (some p) (some (n,k)) = .established
    (fits .junior ↔ 2*k ≤ n ∧ n ≤ 3*k) ∧
    (fits .bachelor ↔ 4*k ≤ n ∧ n ≤ 5*k) ∧
    (fits .master ↔ 2*k ≤ n ∧ n ≤ 3*k) ∧
    (fits .doctoral ↔ 3*k ≤ n ∧ n ≤ 4*k) := by
  simp [inBand, bands, FactStatus.ofBool, List.any_cons]
  <;> grind

theorem endpoints (p : Program) :
    let lo := match p with
      | .junior | .master => 2
      | .bachelor => 4
      | .doctoral => 3
    let test := fun n => inBand.expected (some p) (some (n,1))
    test (lo-1) = .negated ∧ test lo = .established ∧
    test (lo+1) = .established ∧ test (lo+2) = .negated := by
  cases p <;> decide

/-- 分别输出适当延长义务的触发、本校调整的明文依据。 -/
@[legal_model] def variation : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 17, "1"⟩,
        "非全日制高等学历教育的修业年限应当适当延长。高等学校根据实际需要，可以对本学校的修业年限作出调整。"⟩
     methods := [.literal]
     conclusion := "非全日制且属高等学历教育触发延长要求。本校有实际需要可调整，两者分别核对。"
     scopeNote := "不量化适当程度，不从本条推断其他规范是否要求批准。"
     externalFacts := ["非全日制、高等学历教育、调整对象属本校、实际需要。"] },
   fun partTime diploma own need => (partTime.and diploma, own.and need)⟩

theorem adjustment_independent (p e o n : FactStatus) :
    ((variation.expected p e o n).1 = .established ↔ p = .established ∧ e = .established) ∧
    ((variation.expected p e o n).2 = .established ↔ o = .established ∧ n = .established) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

/-- 同一高校两类举办依据分开取证。只在归类唯一明确时检查相应体制。 -/
@[legal_model] def governance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 39, "1"⟩,
        "国家举办的高等学校实行中国共产党高等学校基层委员会领导下的校长负责制。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 39, "2"⟩,
        "社会力量举办的高等学校的内部管理体制按照国家有关社会力量办学的规定确定。"⟩, .relatedProvision, "社会力量举办时转致国家有关规定。"⟩]
     methods := [.literal]
     conclusion := "国家举办须同时落实党委领导和校长负责，社会力量举办另查其适用规定。"
     scopeNote := "仅查内部体制，不由举办者推定校内具体任免有效。"
     externalFacts := ["国家举办、社会力量举办、党委领导、该领导下校长负责、符合社会力量办学规定。"] },
   fun state social leadership responsibility compliance =>
     match state, social with
     | .established, .negated => leadership.and responsibility
     | .negated, .established => compliance
     | _, _ => .undetermined⟩

theorem distinct_regimes (l r c : FactStatus) :
    (governance.expected .established .negated l r c = .established ↔
      l = .established ∧ r = .established) ∧
    governance.expected .negated .established l r c = c :=
  ⟨FactStatus.and_eq_established_iff _ _, rfl⟩

theorem ambiguous_sponsor (s l r c : FactStatus) :
    governance.expected s s l r c = .undetermined ∧
    governance.expected s .undetermined l r c = .undetermined ∧
    governance.expected .undetermined s l r c = .undetermined := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

/-- 国家举办高校设置内部机构并任命负责人。分别检查设置、任职两组分工。 -/
@[legal_model] def internalOffice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 41, "1.3"⟩,
        "（三）拟订内部组织机构的设置方案，推荐副校长人选，任免内部组织机构的负责人；"⟩
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 41, "1"⟩,
        "高等学校的校长全面负责本学校的教学、科学研究和其他行政管理工作，行使下列职权："⟩, .relatedProvision, "校长职权的主体。"⟩,
       ⟨governance.reading.source, .relatedProvision, "国家举办高校。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 39, "1"⟩,
        "讨论决定学校内部组织机构的设置和内部组织机构负责人的人选"⟩, .relatedProvision, "党委讨论决定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "校长拟订设置方案、任命负责人，分别与党委对设置、人选的讨论决定配对。"
     scopeNote := "只查国家举办高校同一机构和同一人选，未推导表决程序或任命效力。"
     externalFacts := ["已核定为国家举办高校、校长拟案、党委决定设置、党委决定人选、校长任命。"] },
   fun state plan setting candidate appoint => match state with
   | .established => (plan.and setting, candidate.and appoint)
   | _ => (.undetermined, .undetermined)⟩

theorem divided_powers (p s c a : FactStatus) :
    ((internalOffice.expected .established p s c a).1 = .established ↔ p = .established ∧ s = .established) ∧
    ((internalOffice.expected .established p s c a).2 = .established ↔ c = .established ∧ a = .established) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

theorem outside_state_regime (p s c a : FactStatus) :
    internalOffice.expected .negated p s c a = (.undetermined, .undetermined) ∧
    internalOffice.expected .undetermined p s c a = (.undetermined, .undetermined) := ⟨rfl,rfl⟩

/-- 第42条按事项分组。末组三类专指前四项以外的其他事项。 -/
@[legal_model, legal_non_action] inductive Matter where
  | discipline | major | teachingPlan | researchPlan
  | teachingResult | researchResult
  | dispute
  | misconduct
  | development | evaluation | standards
  deriving DecidableEq, Repr

@[legal_model] def plans : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.1"⟩,
        "（一）审议学科建设、专业设置，教学、科学研究计划方案；"⟩
     methods := [.literal]
     conclusion := "学科建设、专业设置及两类计划方案须审议。"
     scopeNote := "只列第1项事项，具体履职另核。" },
   [.discipline, .major, .teachingPlan, .researchPlan]⟩

@[legal_model] def plansTerms : LegalModel.EnumerationMapping plans :=
  { entries := [("学科建设", [.discipline]), ("专业设置", [.major]), ("教学", [.teachingPlan]), ("科学研究计划方案", [.researchPlan])] }

@[legal_model] def results : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.2"⟩,
        "（二）评定教学、科学研究成果；"⟩
     methods := [.literal]
     conclusion := "教学与科研成果均属评定对象。"
     scopeNote := "只列第2项事项，具体履职另核。" },
   [.teachingResult, .researchResult]⟩

@[legal_model] def resultsTerms : LegalModel.EnumerationMapping results :=
  { entries := [("教学", [.teachingResult]), ("科学研究成果", [.researchResult])] }

@[legal_model] def disputes : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.3"⟩,
        "（三）调查、处理学术纠纷；"⟩
     methods := [.literal]
     conclusion := "纠纷对应调查与处理。"
     scopeNote := "只列第3项事项，具体履职另核。" },
   [.dispute]⟩

@[legal_model] def disputesTerms : LegalModel.EnumerationMapping disputes :=
  { entries := [("学术纠纷", [.dispute])] }

@[legal_model] def misconduct : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.4"⟩,
        "（四）调查、认定学术不端行为；"⟩
     methods := [.literal]
     conclusion := "不端行为对应调查与认定。"
     scopeNote := "只列第4项事项，具体履职另核。" },
   [.misconduct]⟩

@[legal_model] def misconductTerms : LegalModel.EnumerationMapping misconduct :=
  { entries := [("学术不端行为", [.misconduct])] }

@[legal_model] def otherMatters : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.5"⟩,
        "（五）按照章程审议、决定有关学术发展、学术评价、学术规范的其他事项。"⟩
     methods := [.literal]
     conclusion := "三类其他事项还要核对章程。"
     scopeNote := "只列第5项事项，具体履职另核。" },
   [.development, .evaluation, .standards]⟩

@[legal_model] def otherMattersTerms : LegalModel.EnumerationMapping otherMatters :=
  { entries := [("学术发展", [.development]), ("学术评价", [.evaluation]), ("学术规范", [.standards])] }

/-- 同一事项的履职证据。章程依据只用于第五项，审议与决定分别核对。 -/
@[legal_model] structure AcademicRecord where
  deliberated : FactStatus
  assessed : FactStatus
  investigated : FactStatus
  handled : FactStatus
  identified : FactStatus
  charterBasis : FactStatus
  decided : FactStatus

@[legal_model] def committee : LegalModel (Option Matter → AcademicRecord → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1"⟩,
        "高等学校设立学术委员会，履行下列职责："⟩
     supporting := [⟨plans.reading.source, .relatedProvision, "学科建设、专业设置及两类计划方案须审议。"⟩,
       ⟨results.reading.source, .relatedProvision, "教学与科研成果均属评定对象。"⟩,
       ⟨disputes.reading.source, .relatedProvision, "纠纷对应调查与处理。"⟩,
       ⟨misconduct.reading.source, .relatedProvision, "不端行为对应调查与认定。"⟩,
       ⟨otherMatters.reading.source, .relatedProvision, "三类其他事项还要核对章程。"⟩]
     methods := [.literal]
     conclusion := "按事项核对学术委员会有依据且完成所列职责的证据。调查还须区分后续处理和认定。"
     scopeNote := "第五项查依章程审议并决定的完整场景，不推定任一事项必有最终决定权。"
     externalFacts := ["事项归类、委员会实际行为、第五项章程依据。"] },
   fun matter f => match matter with
   | none => .undetermined
   | some m =>
     if m ∈ plans.expected then f.deliberated
     else if m ∈ results.expected then f.assessed
     else if m ∈ disputes.expected then f.investigated.and f.handled
     else if m ∈ misconduct.expected then f.investigated.and f.identified
     else if m ∈ otherMatters.expected then FactStatus.all [f.charterBasis, f.deliberated, f.decided]
     else .undetermined⟩

theorem committee_routes (f : AcademicRecord) (m : Matter) :
    committee.expected (some m) f = match m with
      | .discipline | .major | .teachingPlan | .researchPlan => f.deliberated
      | .teachingResult | .researchResult => f.assessed
      | .dispute => f.investigated.and f.handled
      | .misconduct => f.investigated.and f.identified
      | .development | .evaluation | .standards =>
        f.charterBasis.and (f.deliberated.and f.decided) := by
  cases m <;> simp [committee, plans, results, disputes, misconduct, otherMatters,
    FactStatus.all, FactStatus.and_established]

theorem unresolved_matter (f : AcademicRecord) :
    committee.expected none f = .undetermined ∧
    committee.expected (some .standards)
      { f with charterBasis := .undetermined, deliberated := .established, decided := .established } =
      .undetermined := by exact ⟨rfl,rfl⟩

theorem handling_is_not_identification (f : AcademicRecord) :
    let g := { f with investigated := .established, handled := .established, identified := .negated }
    committee.expected (some .dispute) g = .established ∧
    committee.expected (some .misconduct) g = .negated := by exact ⟨rfl,rfl⟩

/-- 助教、讲师、副教授、教授。 -/
@[legal_model, legal_non_action] inductive Rank where
  | assistant | lecturer | associate | professor
  deriving DecidableEq, Repr

@[legal_model] def ranks : LegalModel (List Rank) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 47, "1"⟩,
        "教师职务设助教、讲师、副教授、教授。"⟩
     methods := [.literal]
     conclusion := "四种职务都要核对基本条件。"
     scopeNote := "不推定学校实际设置全部职务。" },
   [.assistant, .lecturer, .associate, .professor]⟩

@[legal_model] def rankTerms : LegalModel.EnumerationMapping ranks :=
  { entries := [("助教", [.assistant]), ("讲师", [.lecturer]), ("副教授", [.associate]), ("教授", [.professor])] }

/-- 对应第2款各项，第三、四项各拆为两个可分别查明的要件。 -/
@[legal_model] structure Basic where
  qualified : FactStatus
  systematicTheory : FactStatus
  teachingAbility : FactStatus
  researchAbility : FactStatus
  courses : FactStatus
  prescribedHours : FactStatus

@[legal_model] def basicConditions : LegalModel (Basic → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2"⟩,
        "高等学校的教师取得前款规定的职务应当具备下列基本条件："⟩
     supporting := [⟨ranks.reading.source, .relatedProvision, "四种职务。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2.1"⟩,
        "（一）取得高等学校教师资格；"⟩, .relatedProvision, "资格。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2.2"⟩,
        "（二）系统地掌握本学科的基础理论；"⟩, .relatedProvision, "本学科基础理论。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2.3"⟩,
        "（三）具备相应职务的教育教学能力和科学研究能力；"⟩, .relatedProvision, "两项能力。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2.4"⟩,
        "（四）承担相应职务的课程和规定课时的教学任务。"⟩, .relatedProvision, "课程和课时。"⟩]
     methods := [.literal]
     conclusion := "各项须同时具备，教学能力不能替代科研能力。"
     scopeNote := "对相应职务检查基本条件，不代替任职评定。"
     externalFacts := ["高校教师资格、系统掌握理论、两种能力、承担相应课程和规定课时。"] },
   fun b => FactStatus.all [b.qualified, b.systematicTheory, b.teachingAbility,
     b.researchAbility, b.courses, b.prescribedHours]⟩

theorem cumulative_basics (b : Basic) :
    basicConditions.expected b = .established ↔
      b.qualified = .established ∧ b.systematicTheory = .established ∧
      b.teachingAbility = .established ∧ b.researchAbility = .established ∧
      b.courses = .established ∧ b.prescribedHours = .established := by
  simp [basicConditions, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 在系统掌握理论之上另查坚实程度。成果的突出程度和作品水平由外部评定。 -/
@[legal_model] structure Senior where
  solidTheory : FactStatus
  teachingExperience : FactStatus
  researchExperience : FactStatus
  teachingDistinction : FactStatus
  paper : FactStatus
  book : FactStatus
  outstandingResults : FactStatus

@[legal_model] def rankConditions : LegalModel (Option Rank → Basic → Senior → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 47, "3"⟩,
        "教授、副教授除应当具备以上基本任职条件外，还应当对本学科具有系统而坚实的基础理论和比较丰富的教学、科学研究经验，教学成绩显著，论文或者著作达到较高水平或者有突出的教学、科学研究成果。"⟩
     supporting := [⟨basicConditions.reading.source, .relatedProvision, "基本条件仍须满足。"⟩]
     methods := [.literal]
     conclusion := "教授、副教授累加理论、经验与教学成绩要求。末段的或者限于作品或成果路径。"
     scopeNote := "仅核第2、3款，具体任职条件及评定结果另查。"
     externalFacts := ["职务、理论坚实程度、两类经验是否比较丰富、教学成绩是否显著、论文或著作是否达到较高水平、教学科研成果是否突出。"] },
   fun rank b s => match rank with
   | none => .undetermined
   | some .assistant | some .lecturer => basicConditions.expected b
   | some .associate | some .professor =>
     FactStatus.all [basicConditions.expected b, s.solidTheory, s.teachingExperience,
       s.researchExperience, s.teachingDistinction, (s.paper.or s.book).or s.outstandingResults]⟩

theorem senior_conditions (r : Rank) (b : Basic) (s : Senior) :
    rankConditions.expected (some r) b s = .established ↔
    basicConditions.expected b = .established ∧
      (r = .assistant ∨ r = .lecturer ∨
        (s.solidTheory = .established ∧ s.teachingExperience = .established ∧
         s.researchExperience = .established ∧ s.teachingDistinction = .established ∧
         (s.paper = .established ∨ s.book = .established ∨ s.outstandingResults = .established))) := by
  have alt (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  cases r <;> simp [rankConditions, FactStatus.all, FactStatus.and_eq_established_iff, alt, or_assoc]

theorem missing_rank (b : Basic) (s : Senior) :
    rankConditions.expected none b s = .undetermined := rfl

/-- 查同一聘任。先核评定、职责条件任期，再独立核双方原则与签约主体。 -/
@[legal_model] structure Appointment where
  reviewedEligible : FactStatus
  duties : FactStatus
  conditions : FactStatus
  term : FactStatus
  equal : FactStatus
  voluntary : FactStatus
  presidentSigned : FactStatus
  teacherSigned : FactStatus

@[legal_model] def appointment : LegalModel (Appointment → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 48, "1"⟩,
        "高等学校实行教师聘任制。教师经评定具备任职条件的，由高等学校按照教师职务的职责、条件和任期聘任。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 48, "2"⟩,
        "高等学校的教师的聘任，应当遵循双方平等自愿的原则，由高等学校校长与受聘教师签订聘任合同。"⟩, .relatedProvision, "平等自愿与合同签订。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 41, "1.4"⟩,
        "（四）聘任与解聘教师以及内部其他工作人员，对学生进行学籍管理并实施奖励或者处分；"⟩, .relatedProvision, "校长的教师聘任职权。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别检查高校聘任的评定与岗位要求、双方平等自愿与签订合同。"
     scopeNote := "不以第47条列明条件替代实际评定，不裁断合同效力。"
     externalFacts := ["聘前经评定具备任职条件、符合职务职责及条件和任期、平等、自愿、校长与受聘教师各自签订同一合同。"] },
   fun a => (FactStatus.all [a.reviewedEligible, a.duties, a.conditions, a.term],
     FactStatus.all [a.equal, a.voluntary, a.presidentSigned, a.teacherSigned])⟩

theorem appointment_checks (a : Appointment) :
    appointment.expected a = (.established, .established) ↔
      (a.reviewedEligible = .established ∧ a.duties = .established ∧
       a.conditions = .established ∧ a.term = .established) ∧
      (a.equal = .established ∧ a.voluntary = .established ∧
       a.presidentSigned = .established ∧ a.teacherSigned = .established) := by
  simp [appointment, FactStatus.all, FactStatus.and_eq_established_iff]

theorem signatures_without_review (a : Appointment) :
    appointment.expected { a with
      reviewedEligible := .negated, equal := .established,
      voluntary := .established, presidentSigned := .established, teacherSigned := .established } =
      (.negated, .established) := rfl

/-- 针对高校教师聘任这一用途。考核覆盖四方面与结果实际用作依据分别查证。 -/
@[legal_model] def assessmentBasis :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 51, "2"⟩,
        "高等学校应当对教师、管理人员和教学辅助人员及其他专业技术人员的思想政治表现、职业道德、业务水平和工作实绩进行考核，考核结果作为聘任或者解聘、晋升、奖励或者处分的依据。"⟩
     methods := [.literal]
     conclusion := "先查考核的四方面是否齐全，再查四方面齐全且结果用作聘任依据。"
     scopeNote := "只取教师聘任场景，不给考核赋权重或由考核推出必聘。"
     externalFacts := ["是否考核思想政治表现、职业道德、业务水平、工作实绩，以及结果是否作为聘任依据。"] },
   fun political ethics proficiency work used =>
     let covered := FactStatus.all [political, ethics, proficiency, work]
     (covered, covered.and used)⟩

theorem assessment_and_use (p e b w u : FactStatus) :
    (assessmentBasis.expected p e b w u).2 = .established ↔
      (p = .established ∧ e = .established ∧ b = .established ∧ w = .established) ∧
      u = .established := by
  simp [assessmentBasis, FactStatus.all, FactStatus.and_eq_established_iff]

theorem use_unverified (u : FactStatus) :
    assessmentBasis.expected .established .established .established .established u =
      (.established, u) := by cases u <;> rfl

/- 按条核对主引与辅引顺序，防止改动条号或款项后计算仍然通过。 -/
example :
    [bands.reading, variation.reading, governance.reading, internalOffice.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun t => (t.provision.article, t.provision.paragraph))) =
    [(17,"1"), (17,"1"), (39,"1"), (39,"2"), (41,"1.3"), (41,"1"), (39,"1"), (39,"1")] := rfl

example :
    (committee.reading.source :: committee.reading.supporting.map (·.source)).map
      (fun t => (t.provision.article, t.provision.paragraph)) =
    [(42,"1"), (42,"1.1"), (42,"1.2"), (42,"1.3"), (42,"1.4"), (42,"1.5")] := rfl

example :
    [basicConditions.reading, rankConditions.reading, appointment.reading, assessmentBasis.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun t => (t.provision.article, t.provision.paragraph))) =
    [(47,"2"), (47,"1"), (47,"2.1"), (47,"2.2"), (47,"2.3"), (47,"2.4"),
     (47,"3"), (47,"2"), (48,"1"), (48,"2"), (41,"1.4"), (51,"2")] := rfl

end CnLaw.Semantics.HigherEducation.Governance

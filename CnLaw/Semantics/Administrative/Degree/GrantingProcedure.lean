import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国学位法》授予条件与两级委员会表决
2024-04-26 通过，2025-01-01 施行。
https://qspfw.moe.gov.cn/html/sublaws/20240428/21723.html

先核第19至21条分层条件，再核第25至27条评阅、答辩与建议，
最后将第10条人数和表决要求用于第24、28条。第9条仅为事项定位依据。
每次核对同一申请、同一阶段。成立仅指所查条件齐备，不决定个案授予。
-/

namespace CnLaw.Semantics.Administrative.Degree.GrantingProcedure
open CnLaw CnLaw.Organization CnLaw.VotingThreshold

@[legal_auxiliary "三值析取成立的通用判准"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 同一层次的教育经历、规定课程考核通过、相应学分修满。 -/
@[legal_model] structure Study where
  education : FactStatus
  coursework : FactStatus
  credits : FactStatus

@[legal_model] def Study.ready (s : Study) :=
  s.education.and (s.coursework.or s.credits)

/-- 毕业环节按单位认可的实际形式核查，开放列举不封闭为论文和设计。 -/
@[legal_model] def bachelor :
    LegalModel (Study → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 19, "1"⟩,
        "接受本科教育，通过规定的课程考核或者修满相应学分，通过毕业论文或者毕业设计等毕业环节审查，表明学位申请人达到下列水平的，授予学士学位："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_079", "2025-01-01", 19, "1.1"⟩,
        "（一）在本学科或者专业领域较好地掌握基础理论、专门知识和基本技能；"⟩, .relatedProvision, "基础理论、专门知识和基本技能合并核定。"⟩,
       ⟨⟨⟨.registered "cn_04_079", "2025-01-01", 19, "1.2"⟩,
        "（二）具有从事学术研究或者承担专业实践工作的初步能力。"⟩, .relatedProvision, "任一初步能力。"⟩]
     conclusion := "本科课程考核与学分择一，毕业环节审查和两项水平仍须具备。"
     scopeNote := "只查学士分层条件。"
     externalFacts := ["本科经历、课程及学分、毕业环节审查、第一项水平、研究和实践初步能力。"] },
   fun s graduation foundation research practice =>
     FactStatus.all [s.ready, graduation, foundation, research.or practice]⟩

theorem bachelor_iff (s : Study) (g f r p : FactStatus) :
    bachelor.expected s g f r p = .established ↔
      (s.education = .established ∧ (s.coursework = .established ∨ s.credits = .established)) ∧
      g = .established ∧ f = .established ∧ (r = .established ∨ p = .established) := by
  simp [bachelor, Study.ready, FactStatus.all, FactStatus.and_eq_established_iff, either]

/-- 仅区分所引各项明确要求能力的两类申请人。类型未核时不能代选。 -/
@[legal_model, legal_non_action] inductive Track where
  | academic
  | professional
  deriving DecidableEq, Repr

@[legal_model] def masterApplicants : LegalModel (List Track) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 20, "1.2"⟩,
        "（二）学术学位申请人应当具有从事学术研究工作的能力，专业学位申请人应当具有承担专业实践工作的能力。"⟩
     methods := [.literal]
     conclusion := "本项分别对学术与专业学位申请人提出要求。"
     scopeNote := "限本项明列的申请人类型。" },
   [.academic, .professional]⟩

@[legal_model] def masterApplicantsMapping : LegalModel.EnumerationMapping masterApplicants where
  entries := [("学术学位申请人", [.academic]), ("专业学位申请人", [.professional])]

@[legal_model] def doctoralApplicants : LegalModel (List Track) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 21, "1.2"⟩,
        "（二）学术学位申请人应当具有独立从事学术研究工作的能力，专业学位申请人应当具有独立承担专业实践工作的能力；"⟩
     methods := [.literal]
     conclusion := "本项分别对学术与专业学位申请人提出要求。"
     scopeNote := "限本项明列的申请人类型。" },
   [.academic, .professional]⟩

@[legal_model] def doctoralApplicantsMapping : LegalModel.EnumerationMapping doctoralApplicants where
  entries := [("学术学位申请人", [.academic]), ("专业学位申请人", [.professional])]

@[legal_model] def innovationApplicants : LegalModel (List Track) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 21, "1.3"⟩,
        "（三）学术学位申请人应当在学术研究领域做出创新性成果，专业学位申请人应当在专业实践领域做出创新性成果。"⟩
     methods := [.literal]
     conclusion := "本项分别对学术与专业学位申请人提出要求。"
     scopeNote := "限本项明列的申请人类型。" },
   [.academic, .professional]⟩

@[legal_model] def innovationApplicantsMapping : LegalModel.EnumerationMapping innovationApplicants where
  entries := [("学术学位申请人", [.academic]), ("专业学位申请人", [.professional])]

/-- 两条研究生路径共用的事实。实践成果须为规定的成果，两个答辩字段均指通过。 -/
@[legal_model] structure Graduate where
  study : Study
  researchTraining : FactStatus
  practiceTraining : FactStatus
  thesisDefense : FactStatus
  prescribedWorkDefense : FactStatus

@[legal_model] def Graduate.ready (g : Graduate) :=
  FactStatus.all [g.study.ready, g.researchTraining.or g.practiceTraining,
    g.thesisDefense.or g.prescribedWorkDefense]

/-- 依所在条项分别输入研究领域、实践领域的评价。 -/
@[legal_model] structure Assessment where
  research : FactStatus
  practice : FactStatus

@[legal_model] def Assessment.forTrack (a : Assessment) : Track → FactStatus
  | .academic => a.research
  | .professional => a.practice

@[legal_model] def master : LegalModel (Graduate → Option Track → FactStatus → Assessment → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 20, "1"⟩,
        "接受硕士研究生教育，通过规定的课程考核或者修满相应学分，完成学术研究训练或者专业实践训练，通过学位论文答辩或者规定的实践成果答辩，表明学位申请人达到下列水平的，授予硕士学位："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_079", "2025-01-01", 20, "1.1"⟩,
        "（一）在本学科或者专业领域掌握坚实的基础理论和系统的专门知识；"⟩, .relatedProvision, "硕士理论与知识水平。"⟩,
       ⟨masterApplicants.reading.source, .relatedProvision, "按类型选能力。"⟩]
     conclusion := "课程、训练、答辩各组内部择一，另须掌握第一项知识且具备对应能力。"
     scopeNote := "硕士研究生。实践成果是否属于规定范围须另核，不按类型推定。"
     externalFacts := ["申请类型、硕士阶段各项事实、坚实基础理论和系统专门知识、研究和实践能力。"] },
   fun g track knowledge ability => match track with
   | none => .undetermined
   | some t => FactStatus.all [g.ready, knowledge, ability.forTrack t]⟩

@[legal_model] def doctorate :
    LegalModel (Graduate → Option Track → FactStatus → Assessment → Assessment → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 21, "1"⟩,
        "接受博士研究生教育，通过规定的课程考核或者修满相应学分，完成学术研究训练或者专业实践训练，通过学位论文答辩或者规定的实践成果答辩，表明学位申请人达到下列水平的，授予博士学位："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_079", "2025-01-01", 21, "1.1"⟩,
        "（一）在本学科或者专业领域掌握坚实全面的基础理论和系统深入的专门知识；"⟩, .relatedProvision, "博士理论与知识水平。"⟩,
       ⟨doctoralApplicants.reading.source, .relatedProvision, "按类型选独立能力。"⟩,
       ⟨innovationApplicants.reading.source, .relatedProvision, "同一领域还须有创新成果。"⟩]
     conclusion := "博士申请的独立能力与创新成果须同时对应所申请的学位类型。"
     scopeNote := "博士研究生。通过答辩不代替创新评价。"
     externalFacts := ["申请类型、博士阶段各项事实、坚实全面的基础理论和系统深入的专门知识、独立能力、创新成果。"] },
   fun g track knowledge independent innovation => match track with
   | none => .undetermined
   | some t => FactStatus.all [g.ready, knowledge, independent.forTrack t, innovation.forTrack t]⟩

theorem master_iff (g : Graduate) (t : Track) (k : FactStatus) (a : Assessment) :
    master.expected g (some t) k a = .established ↔
      ((g.study.education = .established ∧
        (g.study.coursework = .established ∨ g.study.credits = .established)) ∧
       (g.researchTraining = .established ∨ g.practiceTraining = .established) ∧
       (g.thesisDefense = .established ∨ g.prescribedWorkDefense = .established)) ∧
      k = .established ∧ (match t with
        | .academic => a.research = .established
        | .professional => a.practice = .established) := by
  cases t <;> simp [Assessment.forTrack, master, Graduate.ready, Study.ready, FactStatus.all, FactStatus.and_eq_established_iff, either]

/-- 专业硕士无论文答辩时，规定成果答辩的核定状态可以直接决定本条结果。 -/
theorem professional_work (w r : FactStatus) :
    master.expected ⟨⟨.established, .negated, .established⟩, .negated, .established,
      .negated, w⟩ (some .professional) .established ⟨r, .established⟩ = w := by
  cases w <;> rfl

theorem doctorate_iff (g : Graduate) (t : Track) (k : FactStatus) (a i : Assessment) :
    doctorate.expected g (some t) k a i = .established ↔
      g.ready = .established ∧ k = .established ∧
      (match t with
       | .academic => a.research = .established ∧ i.research = .established
       | .professional => a.practice = .established ∧ i.practice = .established) := by
  cases t <;> simp [doctorate, Assessment.forTrack, FactStatus.all, FactStatus.and_eq_established_iff]

theorem professional_innovation (g : Graduate) (h : g.ready = .established) (r i : FactStatus) :
    doctorate.expected g (some .professional) .established ⟨r, .established⟩ ⟨.established, i⟩ = i := by
  simp only [doctorate, h]
  cases i <;> rfl

theorem unknown_track (g : Graduate) (k : FactStatus) (a i : Assessment) :
    master.expected g none k a = .undetermined ∧
    doctorate.expected g none k a i = .undetermined := by
  constructor <;> rfl

/-! 第25至27条。专家评阅、答辩委员会表决与未达博士水平时的建议分开判断。 -/

/-- 同一份论文或实践成果。第一项查组织答辩前送评，第二项查进入答辩的条件。 -/
@[legal_model] def review :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 25, "2"⟩,
        "经专家评阅，符合学位授予单位规定的，进入答辩程序。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_079", "2025-01-01", 25, "1"⟩,
        "申请硕士、博士学位的，学位授予单位应当在组织答辩前，将学位申请人的学位论文或者实践成果送专家评阅。"⟩, .relatedProvision, "授予单位送专家评阅的时间要求。"⟩]
     conclusion := "先送评的义务履行情况独立核对。进入答辩须已经专家评阅且符合单位规定。"
     scopeNote := "硕士、博士申请。送评时间不直接决定专家意见，不推断迟送的效力。"
     externalFacts := ["组织答辩前已送专家、进入答辩前已经评阅、符合单位规定。"] },
   fun sent reviewed conforms => (sent, reviewed.and conforms)⟩

theorem review_steps (s r c : FactStatus) :
    review.expected s r c = (.established, .established) ↔
      s = .established ∧ r = .established ∧ c = .established := by
  simp [review, FactStatus.and_eq_established_iff]

/-- 全体人数、赞成通过答辩票数。零分母或超额票数不能判票。 -/
@[legal_model] def defenseVote : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 26, "3"⟩,
        "答辩以投票方式表决，由全体组成人员的三分之二以上通过。"⟩
     methods := [.literal]
     conclusion := "全体为分母，以上含本数。"
     scopeNote := "仅查已投票的答辩票数，不查组成和公开程序。"
     externalFacts := ["全体人数与赞成票数均须核实。"] },
   fun n y => if n = 0 ∨ n < y then .undetermined
     else if atLeastTwoThirds.meets y n then .established else .negated⟩

/-- 同一份已核票数分别代入硕士、博士人数条件。外单位专家数只用于博士。 -/
@[legal_model] def defense :
    LegalModel (Nat → Nat → Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 26, "1"⟩,
        "学位授予单位应当按照学科、专业组织硕士、博士学位答辩委员会。硕士学位答辩委员会组成人员应当不少于三人。博士学位答辩委员会组成人员应当不少于五人，其中学位授予单位以外的专家应当不少于二人。"⟩
     methods := [.literal]
     supporting := [⟨defenseVote.reading.source, .relatedProvision, "两个层次均按全体计票。"⟩]
     conclusion := "不少于含本数。硕士至少三人，博士至少五人且其中至少两位外单位专家。"
     scopeNote := "两个结果分别供硕士和博士试算。仅查组成数量和票数，不据此认定答辩程序全部合法。"
     externalFacts := ["全体人数、赞成票、博士委员会中授予单位以外的专家人数。"] },
   fun n y outside =>
     let vote := defenseVote.expected n y
     if n = 0 ∨ n < y then (.undetermined, .undetermined)
     else (if 3 ≤ n then vote else .negated,
           if n < outside then .undetermined
           else if 5 ≤ n ∧ 2 ≤ outside then vote else .negated)⟩

theorem defense_vote_iff (n y : Nat) :
    defenseVote.expected n y = .established ↔ 0 < n ∧ y ≤ n ∧ 2*n ≤ 3*y := by
  simp only [defenseVote, atLeastTwoThirds, RatioThreshold.meets]
  grind

theorem panel_iff (n y e : Nat) :
    ((defense.expected n y e).1 = .established ↔ 3 ≤ n ∧ y ≤ n ∧ 2*n ≤ 3*y) ∧
    ((defense.expected n y e).2 = .established ↔
      5 ≤ n ∧ 2 ≤ e ∧ e ≤ n ∧ y ≤ n ∧ 2*n ≤ 3*y) := by
  simp only [defense, defenseVote, atLeastTwoThirds, RatioThreshold.meets]
  grind

theorem invalid_defense (n y e : Nat) :
    ((defense.expected n y e).1 = .undetermined ↔ n = 0 ∨ n < y) ∧
    ((defense.expected n y e).2 = .undetermined ↔ n = 0 ∨ n < y ∨ n < e) := by
  simp only [defense, defenseVote, atLeastTwoThirds, RatioThreshold.meets]
  grind

/-- 任意至少三人的答辩委员会均可比较向上取整后的最低票及相邻票。 -/
theorem defense_cutoff (n : Nat) (h : 3 ≤ n) :
    let k := (2*n + 2) / 3
    defenseVote.expected n (k-1) = .negated ∧
    defenseVote.expected n k = .established ∧
    defenseVote.expected n (k+1) = .established := by
  simp only [defenseVote, atLeastTwoThirds, RatioThreshold.meets]
  grind

/-- 即使全票赞成，委员会规模与博士外单位专家人数仍分别约束结果。 -/
theorem unanimous_panels (e : Nat) :
    (defense.expected 2 2 e).1 = .negated ∧
    (defense.expected 3 3 e).1 = .established ∧
    (defense.expected 4 4 e).1 = .established ∧
    (defense.expected 4 4 e).2 ≠ .established ∧
    ((defense.expected 5 5 e).2 = .established ↔ 2 ≤ e ∧ e ≤ 5) ∧
    ((defense.expected 6 6 e).2 = .established ↔ 2 ≤ e ∧ e ≤ 6) := by
  simp only [defense, defenseVote, atLeastTwoThirds, RatioThreshold.meets]
  grind

example : defense.expected 3 2 0 = (.established, .negated) ∧
    defense.expected 5 4 1 = (.established, .negated) ∧
    defense.expected 5 4 2 = (.established, .established) := by decide

/-- 博士答辩委员会作建议的条件。尚未获同单位同学科、专业硕士学位须单独查证。 -/
@[legal_model] def recommendMaster :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 27, "2"⟩,
        "博士学位答辩委员会认为学位申请人虽未达到博士学位的水平，但已达到硕士学位的水平，且学位申请人尚未获得过本单位该学科、专业硕士学位的，经学位申请人同意，可以作出建议授予硕士学位的决议，报送学位评定委员会审定。"⟩
     methods := [.literal]
     conclusion := "委员会认定未达博士而已达硕士水平，且无同单位该学科、专业硕士学位取得史并经本人同意，才有本款建议依据。"
     scopeNote := "只判博士答辩委员会建议权限。建议须报评定委员会审定，不自动授予。"
     externalFacts := ["委员会的两项水平判断、是否曾获所指硕士学位、申请人同意。"] },
   fun doctoral masters prior consent => FactStatus.all [doctoral.not, masters, prior.not, consent]⟩

theorem recommendation_iff (d m p c : FactStatus) :
    recommendMaster.expected d m p c = .established ↔
      d = .negated ∧ m = .established ∧ p = .negated ∧ c = .established := by
  cases d <;> cases p <;>
    simp [recommendMaster, FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.not]

/-! 第10、24、28条。只查学位评定委员会本身召开会议投票决定是否授予的情形。 -/

/-- 同一会议全体、出席、赞成所议决议的人数。票数不指示议案是授予还是不授予。 -/
@[legal_model] structure Meeting where
  total : Nat
  present : Nat
  yes : Nat

/-- 未核实整组数字或记录不可能时保留未定。 -/
@[legal_model] def council : LegalModel (Option Meeting → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 10, "2"⟩,
        "学位评定委员会作出决议，应当以会议的方式进行。审议本法第九条第一款第一项至第四项所列事项或者其他重大事项的，会议应当有全体组成人员的三分之二以上出席。决议事项以投票方式表决，由全体组成人员的过半数通过。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_079", "2025-01-01", 10, "1"⟩,
        "学位评定委员会由学位授予单位具有高级专业技术职务的负责人、教学科研人员组成，其组成人员应当为不少于九人的单数。学位评定委员会主席由学位授予单位主要行政负责人担任。"⟩, .relatedProvision, "只取总人数和奇偶要求。"⟩,
       ⟨⟨⟨.registered "cn_04_079", "2025-01-01", 9, "1.3"⟩,
        "（三）作出授予、不授予、撤销相应学位的决议；"⟩, .relatedProvision, "授予与不授予决议属于特别出席要求的事项。"⟩]
     conclusion := "至少九人的单数。是否授予须全体三分之二以上出席，赞成票须严格超过全体一半。"
     scopeNote := "只核评定委员会会议投票的数量要求，不核人员职务、主席或分委员会受托范围。"
     assumptions := ["按出席成员一人至多一票核对记录，不扣减全体基数。"]
     externalFacts := ["同一次会议的三项人数。"] },
   fun record => match record with
   | none => .undetermined
   | some m =>
     if m.total = 0 ∨ m.total < m.present ∨ m.present < m.yes then .undetermined
     else if 9 ≤ m.total ∧ m.total % 2 = 1 ∧
       atLeastTwoThirds.meets m.present m.total ∧ strictHalf.meets m.yes m.total
     then .established else .negated⟩

theorem council_iff (n p y : Nat) :
    council.expected (some ⟨n,p,y⟩) = .established ↔
      9 ≤ n ∧ n % 2 = 1 ∧ y ≤ p ∧ p ≤ n ∧ 2*n ≤ 3*p ∧ n < 2*y := by
  simp only [council, atLeastTwoThirds, strictHalf, RatioThreshold.meets]
  grind

theorem unknown_council (r : Option Meeting) :
    council.expected r = .undetermined ↔ r = none ∨
      ∃ m, r = some m ∧ (m.total = 0 ∨ m.total < m.present ∨ m.present < m.yes) := by
  cases r <;> simp [council] <;> grind

/-- 固定合规奇数规模，恰达两项最低数时任一项少一人均不够，多一人仍合格。 -/
theorem council_cutoffs (n : Nat) (h : 9 ≤ n) (odd : n % 2 = 1) :
    let p := (2*n+2)/3
    let y := n/2+1
    council.expected (some ⟨n,p,y⟩) = .established ∧
    council.expected (some ⟨n,p-1,y⟩) = .negated ∧
    council.expected (some ⟨n,p,y-1⟩) = .negated ∧
    council.expected (some ⟨n,p+1,y⟩) = .established ∧
    council.expected (some ⟨n,p,y+1⟩) = .established := by
  simp only [council, atLeastTwoThirds, strictHalf, RatioThreshold.meets]
  grind

/-- 刚达出席线时，差一票可能仍超过出席者半数。 -/
theorem present_majority_insufficient (n : Nat) (h : 9 ≤ n) (odd : n % 2 = 1) :
    let p := (2*n+2)/3
    p < 2*(n/2) ∧ council.expected (some ⟨n,p,n/2⟩) = .negated := by
  simp only [council, atLeastTwoThirds, strictHalf, RatioThreshold.meets]
  grind

/-- 学士申请由评定委员会组织审查，另查本次决议的数量条件。 -/
@[legal_model] def bachelorDecision : LegalModel (FactStatus → Option Meeting → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 24, "1"⟩,
        "申请学士学位的，由学位评定委员会组织审查，作出是否授予学士学位的决议。"⟩
     methods := [.literal]
     supporting := [⟨council.reading.source, .relatedProvision, "决定是否授予的会议表决。"⟩]
     conclusion := "学士审查与评定委员会决议分别核对。"
     scopeNote := "只核组织审查和决议数量，不推定决议方向。"
     externalFacts := ["评定委员会是否已组织审查、会议投票记录。"] },
   fun examined r => (council.expected r).and examined⟩

theorem bachelor_decision_iff (x : FactStatus) (r : Option Meeting) :
    bachelorDecision.expected x r = .established ↔
      council.expected r = .established ∧ x = .established := by
  simp only [bachelorDecision, FactStatus.and_eq_established_iff]

@[legal_model] def graduateDecision :
    LegalModel (FactStatus → FactStatus → Option Meeting → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 28, "1"⟩,
        "学位评定委员会应当根据答辩委员会的决议，在对学位申请进行审核的基础上，作出是否授予硕士、博士学位的决议。"⟩
     methods := [.literal]
     supporting := [⟨council.reading.source, .relatedProvision, "决定是否授予的会议表决。"⟩]
     conclusion := "以答辩决议为据、先审核申请并达到评定会议数量要求，三者缺一不可。"
     scopeNote := "硕士、博士是否授予。所依据的答辩决议可以是未通过，不把通过答辩当作已获学位。"
     externalFacts := ["评定委员会是否依据答辩委员会决议、是否已审核申请、会议投票记录。"] },
   fun based checked r => FactStatus.all [based, checked, council.expected r]⟩

theorem graduate_decision_iff (b c : FactStatus) (r : Option Meeting) :
    graduateDecision.expected b c r = .established ↔
      b = .established ∧ c = .established ∧ council.expected r = .established := by
  simp [graduateDecision, FactStatus.all, FactStatus.and_eq_established_iff]

theorem missing_minutes (b c : FactStatus) (hb : b ≠ .negated) (hc : c ≠ .negated) :
    graduateDecision.expected b c none = .undetermined ∧
    bachelorDecision.expected c none = .undetermined := by
  cases b <;> cases c <;> first | contradiction | decide

/- 相邻条文多处同文。逐组锁定主引及辅引位置，避免把硕士条件错挂到博士，
或把评定委员会与答辩委员会的表决依据对调。 -/
example :
    [bachelor.reading, master.reading, doctorate.reading, review.reading,
      defense.reading, recommendMaster.reading, council.reading, bachelorDecision.reading,
      graduateDecision.reading].map (fun r =>
        (r.source :: r.supporting.map (·.source)).map
          (fun s => (s.provision.article, s.provision.paragraph))) =
      [[(19,"1"), (19,"1.1"), (19,"1.2")],
       [(20,"1"), (20,"1.1"), (20,"1.2")],
       [(21,"1"), (21,"1.1"), (21,"1.2"), (21,"1.3")],
       [(25,"2"), (25,"1")], [(26,"1"), (26,"3")], [(27,"2")],
       [(10,"2"), (10,"1"), (9,"1.3")], [(24,"1"), (10,"2")], [(28,"1"), (10,"2")]] := by
  rfl

end CnLaw.Semantics.Administrative.Degree.GrantingProcedure

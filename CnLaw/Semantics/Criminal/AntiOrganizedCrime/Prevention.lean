import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反有组织犯罪法》组织认定、预防义务与涉案财产
2021-12-24 通过，2022-05-01 施行。深圳市公安局公布文本
https://ga.sz.gov.cn/gkmlpt/content/10/10958/post_10958629.html

先核第2、23条的犯罪范围，再看第11、15、19条的主体和期限，
最后分开第45条的追缴、没收与第49条的程序救济。
每次核对同一事件或同一笔财物。三值判断只回答指定条件，不作个案裁判。
-/

namespace CnLaw.Semantics.AntiOrganizedCrime.Prevention
open CnLaw Organization

@[legal_auxiliary "复用三值析取的真值表，供下列各条证明化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的真值表"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-- 恶势力组织定义中的手段类别。 -/
@[legal_model, legal_non_action] inductive Means where
  | violence | threat | other
  deriving DecidableEq

@[legal_model] def means : LegalModel (List Means) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 2 "2" "以暴力、威胁或者其他手段"
     methods := [.literal]
     conclusion := "其他手段是开放类别，不因未发现暴力或威胁就自动成立。"
     scopeNote := "只列本款范围，具体事实另核。" },
   [.violence, .threat, .other]⟩

@[legal_model] def meansTerms : LegalModel.EnumerationMapping means :=
  { entries := [("暴力", [.violence]), ("威胁", [.threat]), ("其他手段", [.other])] }

/-- 同一犯罪组织的事实。多次活动须在相应地域或行业内核定。
秩序受扰按原文整体取证，不从单项影响自动推定。 -/
@[legal_model] structure Group where
  criminalGroup : FactStatus
  oftenTogether : FactStatus
  used : Means → FactStatus
  repeatedInArea : FactStatus
  repeatedInIndustry : FactStatus
  wrongdoing : FactStatus
  oppressingPeople : FactStatus
  orderDisrupted : FactStatus
  adverseImpact : FactStatus
  mafia : FactStatus

@[legal_model] def evil : LegalModel (Group → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 2 "2"
        "本法所称恶势力组织，是指经常纠集在一起，以暴力、威胁或者其他手段，在一定区域或者行业领域内多次实施违法犯罪活动，为非作恶，欺压群众，扰乱社会秩序、经济秩序，造成较为恶劣的社会影响，但尚未形成黑社会性质组织的犯罪组织。"
     methods := [.literal]
     conclusion := "手段与地域或行业分别择一，其余要件累积。尚未形成黑社会性质组织须有否定认定。"
     scopeNote := "只认定本法恶势力组织。其他手段须独立核实，未自行设定次数或影响程度。"
     externalFacts := ["犯罪组织属性、纠集及活动方式、为非作恶、欺压群众、秩序及社会影响、黑社会性质组织认定。"] },
   fun g => FactStatus.all [g.criminalGroup, g.oftenTogether, (g.used .violence).or ((g.used .threat).or (g.used .other)),
     g.repeatedInArea.or g.repeatedInIndustry, g.wrongdoing, g.oppressingPeople,
     g.orderDisrupted, g.adverseImpact, g.mafia.not]⟩

theorem evil_iff (g : Group) :
    evil.expected g = .established ↔
      g.criminalGroup = .established ∧ g.oftenTogether = .established ∧
      (g.used .violence = .established ∨ g.used .threat = .established ∨ g.used .other = .established) ∧
      (g.repeatedInArea = .established ∨ g.repeatedInIndustry = .established) ∧
      g.wrongdoing = .established ∧ g.oppressingPeople = .established ∧
      g.orderDisrupted = .established ∧ g.adverseImpact = .established ∧ g.mafia = .negated := by
  simp [evil, FactStatus.all, FactStatus.and_eq_established_iff, either, negative]

/-- 刑法转引罪名与该组织实施的具体犯罪分开核定。 -/
@[legal_model] def organized : LegalModel (Group → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 2 "1"
        "本法所称有组织犯罪，是指《中华人民共和国刑法》第二百九十四条规定的组织、领导、参加黑社会性质组织犯罪，以及黑社会性质组织、恶势力组织实施的犯罪。"
     methods := [.literal, .systematic]
     conclusion := "刑法转引的罪名独立成立，另一途径要求相应组织实施犯罪。"
     scopeNote := "核第一款两条路径，不判第三款境外情形。黑社会性质组织认定与否定犯罪组织属性相冲突时待定。"
     supporting := [⟨evil.reading.source, .relatedProvision, "恶势力组织的专门定义。"⟩]
     externalFacts := ["刑法第二百九十四条所指组织、领导、参加犯罪及该组织实施犯罪事实。"] },
   fun g named committed =>
     if g.mafia = .established ∧ g.criminalGroup = .negated then .undetermined
     else named.or (committed.and (g.mafia.or (evil.expected g)))⟩

theorem organized_iff (g : Group) (n c : FactStatus) :
    organized.expected g n c = .established ↔
      ¬(g.mafia = .established ∧ g.criminalGroup = .negated) ∧
      (n = .established ∨ c = .established ∧ (g.mafia = .established ∨ evil.expected g = .established)) := by
  simp only [organized]
  split <;> simp [either, FactStatus.and_eq_established_iff] <;> grind

theorem inconsistent_group (g : Group) (n c : FactStatus)
    (h : g.mafia = .established) (k : g.criminalGroup = .negated) :
    organized.expected g n c = .undetermined := by simp [organized, h, k]

/-- 同一组织达到黑社会性质时不能再按恶势力认定，但其犯罪仍属第一款。 -/
theorem distinct_groups (g : Group) (n : FactStatus) (h : g.mafia = .established)
    (hc : g.criminalGroup ≠ .negated) :
    evil.expected g = .negated ∧ organized.expected g n .established = .established := by
  constructor
  · have drop (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
    simp only [evil, FactStatus.all, h, FactStatus.not, drop, FactStatus.and_established]
  · exact (organized_iff ..).2 ⟨fun t => hc t.2, .inr ⟨rfl, .inl h⟩⟩

example :
    let g : Group := ⟨.established, .established, (fun | .other => .established | _ => .negated),
      .negated, .established, .established, .established, .established, .established, .undetermined⟩
    evil.expected g = .undetermined ∧
    evil.expected {g with mafia := .negated} = .established := by decide

@[legal_model] def online : LegalModel (Group → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 23 "1"
        "利用网络实施的犯罪，符合本法第二条规定的，应当认定为有组织犯罪。"
     methods := [.literal, .systematic]
     conclusion := "利用网络仍须核对第二条，网络本身不足以完成认定。"
     scopeNote := "只检验第一款在第二条第一款范围内的应当认定条件。"
     supporting := [⟨organized.reading.source, .relatedProvision, "转引的犯罪范围。"⟩]
     externalFacts := ["同一犯罪是否利用网络实施。"] },
   fun g named committed network => network.and (organized.expected g named committed)⟩

theorem online_iff (g : Group) (n c w : FactStatus) :
    online.expected g n c w = .established ↔ w = .established ∧
      ¬(g.mafia = .established ∧ g.criminalGroup = .negated) ∧
      (n = .established ∨ c = .established ∧
        (g.mafia = .established ∨ evil.expected g = .established)) := by
  simp only [online, FactStatus.and_eq_established_iff, organized_iff]

/-- 学校发现的三种情形，以及本次履行的四项事实。 -/
@[legal_model] structure Campus where
  school : FactStatus
  safetyOrderIncident : FactStatus
  recruitment : FactStatus
  studentParticipation : FactStatus
  timelyStop : FactStatus
  prevention : FactStatus
  policeReport : FactStatus
  educationReport : FactStatus

/-- 分别返回义务触发和触发后全部履行。 -/
@[legal_model] def campusDuties : LegalModel (Campus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 11 "2"
        "学校发现有组织犯罪侵害学生人身、财产安全，妨害校园及周边秩序的，有组织犯罪组织在学生中发展成员的，或者学生参加有组织犯罪活动的，应当及时制止，采取防范措施，并向公安机关和教育行政部门报告。"
     methods := [.literal]
     conclusion := "任一发现情形触发。制止、防范与向两部门报告须一并核对。"
     scopeNote := "仅查学校。首种安全与秩序情形整体核定，只有零散事实时该项待定。"
     externalFacts := ["学校身份、学校发现的事实、制止及时性、防范措施及两个报告去向。"] },
   fun s => if s.school = .established then
     let due := s.safetyOrderIncident.or (s.recruitment.or s.studentParticipation)
     (due, FactStatus.all [due, s.timelyStop, s.prevention, s.policeReport, s.educationReport])
   else (.undetermined, .undetermined)⟩

theorem campus_iff (s : Campus) :
    (campusDuties.expected s).2 = .established ↔ s.school = .established ∧
      (s.safetyOrderIncident = .established ∨ s.recruitment = .established ∨
        s.studentParticipation = .established) ∧ s.timelyStop = .established ∧
      s.prevention = .established ∧ s.policeReport = .established ∧ s.educationReport = .established := by
  by_cases h : s.school = .established <;>
    simp [campusDuties, h, FactStatus.all, FactStatus.and_eq_established_iff, either]

example : campusDuties.expected ⟨.established, .undetermined, .established, .negated,
    .established, .established, .established, .negated⟩ = (.established, .negated) := by decide

/-- 重点管理对象分别为区域、行业领域和场所。 -/
@[legal_model, legal_non_action] inductive Focus where
  | area | industry | site
  deriving DecidableEq

@[legal_model] def targets : LegalModel (List Focus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 15 "2" "重点区域、行业领域或者场所"
     methods := [.literal]
     conclusion := "重点限定三类对象，行业领域单独成类。"
     scopeNote := "仅列管理对象，不认定现实指定。" },
   [.area, .industry, .site]⟩

@[legal_model] def targetTerms : LegalModel.EnumerationMapping targets :=
  { entries := [("区域", [.area]), ("行业领域", [.industry]), ("场所", [.site])] }

/-- 逐类核对管理关系与重点指定，避免把管理甲类和指定乙类拼接。 -/
@[legal_model] def management :
    LegalModel ((Focus → FactStatus) → (Focus → FactStatus) → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 15 "2"
        "重点区域、行业领域或者场所的管理单位应当采取有效措施，加强管理，并及时将工作情况向公安机关反馈。"
     methods := [.literal]
     conclusion := "同一对象既属重点又由该单位管理时，须采取有效措施、加强管理并及时向公安机关反馈。"
     scopeNote := "返回已触发且全部履行的状态，不能核定任何对应关系时不评价履行。"
     externalFacts := ["逐类同一对象的重点资格与管理关系、措施有效性、管理加强及及时反馈情况。"] },
   fun designated manages effective strengthened feedback =>
     let hit := fun k => (designated k).and (manages k)
     if (hit .area).or ((hit .industry).or (hit .site)) = .established then
       effective.and (strengthened.and feedback)
     else .undetermined⟩

theorem management_iff (d m : Focus → FactStatus) (e s f : FactStatus) :
    management.expected d m e s f = .established ↔
      (∃ k ∈ targets.expected, d k = .established ∧ m k = .established) ∧
      e = .established ∧ s = .established ∧ f = .established := by
  simp [management, targets, either, FactStatus.and_eq_established_iff]
  split <;> simp_all [FactStatus.and_eq_established_iff] <;> grind

/-- 依法从刑罚执行完毕之日起量得的完整年数和是否还有不足一年的余期。 -/
@[legal_model] def ceiling : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 19 "1" "报告期限不超过五年。"
     methods := [.literal]
     conclusion := "不超过含恰好五年。满五年后有任何余期即超限。"
     scopeNote := "只核上限，零期限不产生实际报告期间。不按固定日数折年。"
     externalFacts := ["完整年数及不足一年的余期是否存在。"] },
   fun years extra => match years with
     | none => .undetermined
     | some y => if y < 5 then .established else if y > 5 then .negated else extra.not⟩

theorem ceiling_iff (y : Nat) (r : FactStatus) :
    ceiling.expected (some y) r = .established ↔ y < 5 ∨ y = 5 ∧ r = .negated := by
  simp only [ceiling]
  (repeat' first | split) <;> simp [negative] <;> grind

theorem ceiling_edges (r : FactStatus) :
    ceiling.expected (some 0) r = .established ∧ ceiling.expected (some 4) r = .established ∧
    ceiling.expected (some 5) r = r.not ∧ ceiling.expected (some 6) r = .negated ∧
    ceiling.expected none r = .undetermined := by cases r <;> decide

/-- 前两项分别核实因组织、因领导黑社会性质组织被判处刑罚。 -/
@[legal_model] structure Proposal where
  sentencedForOrganizing : FactStatus
  sentencedForLeading : FactStatus
  cityOrHigherPolice : FactStatus
  fromCompletion : FactStatus

/-- 核拟作决定的明示条件，不从可决定推得已作决定。 -/
@[legal_model] def reporting : LegalModel (Proposal → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 19 "1"
        "对因组织、领导黑社会性质组织被判处刑罚的人员，设区的市级以上公安机关可以决定其自刑罚执行完毕之日起，按照国家有关规定向公安机关报告个人财产及日常活动。报告期限不超过五年。"
     methods := [.literal]
     conclusion := "组织或领导任一判刑事由即可。决定机关须为设区的市级以上公安机关，报告从刑罚执行完毕之日起算。"
     scopeNote := "仅核向公安机关报告个人财产及日常活动的法定对象、机关层级、起点和上限。主体不明或范围外不判断权限。"
     externalFacts := ["判刑事由、决定机关、拟定起点和期限。具体管辖和决定书手续另核。"] },
   fun p y r =>
     if (p.sentencedForOrganizing.or p.sentencedForLeading) = .established ∧
        p.cityOrHigherPolice = .established then p.fromCompletion.and (ceiling.expected y r)
     else .undetermined⟩

theorem reporting_iff (p : Proposal) (y : Nat) (r : FactStatus) :
    reporting.expected p (some y) r = .established ↔
      (p.sentencedForOrganizing = .established ∨ p.sentencedForLeading = .established) ∧
      p.cityOrHigherPolice = .established ∧ p.fromCompletion = .established ∧
      (y < 5 ∨ y = 5 ∧ r = .negated) := by
  simp only [reporting, either]
  split <;> simp [FactStatus.and_eq_established_iff, ceiling_iff] <;> grind

theorem missing_term (p : Proposal) (r : FactStatus) :
    reporting.expected p none r = .negated ↔
      (p.sentencedForOrganizing = .established ∨ p.sentencedForLeading = .established) ∧
      p.cityOrHigherPolice = .established ∧ p.fromCompletion = .negated := by
  simp only [reporting, either, (ceiling_edges r).2.2.2.2]
  split <;> cases p.fromCompletion <;> simp [FactStatus.and] <;> grind

theorem outside_reporting (p : Proposal) (y : Option Nat) (r : FactStatus)
    (h : p.sentencedForOrganizing = .negated) (k : p.sentencedForLeading = .negated) :
    reporting.expected p y r = .undetermined := by simp [reporting, h, k, FactStatus.or]

example : reporting.expected ⟨.negated, .established, .established, .established⟩
    (some 5) .negated = .established := by decide

/-- 被告人同一笔财产。来源说明能力为正向事实，不能说明须经否定核定。 -/
@[legal_model] structure Asset where
  defendant : FactStatus
  mafiaConvictionAndSentenceFactsClear : FactStatus
  obtainedDuringCrime : FactStatus
  evidenceHighlyProbable : FactStatus
  canExplainLawfulSource : FactStatus

@[legal_model] def recovery : LegalModel (Asset → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 45 "3"
        "被告人实施黑社会性质组织犯罪的定罪量刑事实已经查清，有证据证明其在犯罪期间获得的财产高度可能属于黑社会性质组织犯罪的违法所得及其孳息、收益，被告人不能说明财产合法来源的，应当依法予以追缴、没收。"
     methods := [.literal]
     conclusion := "定罪量刑事实查清、犯罪期间取得、证据达到高度可能和不能说明合法来源共同触发依法追缴、没收。"
     scopeNote := "仅限本款被告人，不推定其他财产合法或排除其他追缴依据。"
     externalFacts := ["黑社会性质组织犯罪的定罪量刑事实、取得时间、属于该犯罪违法所得及其孳息、收益的证据评价和来源说明能力。"] },
   fun x => if x.defendant = .established then
     FactStatus.all [x.mafiaConvictionAndSentenceFactsClear, x.obtainedDuringCrime,
       x.evidenceHighlyProbable, x.canExplainLawfulSource.not]
   else .undetermined⟩

theorem recovery_iff (x : Asset) :
    recovery.expected x = .established ↔ x.defendant = .established ∧
      x.mafiaConvictionAndSentenceFactsClear = .established ∧ x.obtainedDuringCrime = .established ∧
      x.evidenceHighlyProbable = .established ∧ x.canExplainLawfulSource = .negated := by
  by_cases h : x.defendant = .established <;>
    simp [recovery, h, FactStatus.all, FactStatus.and_eq_established_iff, negative]

theorem proof_limits (e a : FactStatus) :
    recovery.expected ⟨.established, .established, .established, e, a⟩ = .undetermined ↔
      (e = .undetermined ∧ a ≠ .established) ∨
      (e = .established ∧ a = .undetermined) := by cases e <;> cases a <;> decide

/-- 异议所指事项的类别，不授予采取措施的权力。 -/
@[legal_model, legal_non_action] inductive Dispute where
  | seal | seizure | freeze | disposal
  deriving DecidableEq

@[legal_model] def subjects : LegalModel (List Dispute) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 49 "1" "查封、扣押、冻结、处置涉案财物"
     methods := [.literal]
     conclusion := "四类异议标的各自足以进入核实程序。"
     scopeNote := "只列本款范围，具体事实另核。" },
   [.seal, .seizure, .freeze, .disposal]⟩

@[legal_model] def subjectsTerms : LegalModel.EnumerationMapping subjects :=
  { entries := [("查封", [.seal]), ("扣押", [.seizure]), ("冻结", [.freeze]), ("处置", [.disposal])] }

/-- 利害关系人就本条所列措施提出异议。逐案核对负有职责的机关。 -/
@[legal_model] def objection :
    LegalModel (FactStatus → FactStatus → (Dispute → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 49 "1"
        "利害关系人对查封、扣押、冻结、处置涉案财物提出异议的，公安机关、人民检察院、人民法院应当及时予以核实，听取其意见，依法作出处理。"
     methods := [.literal]
     conclusion := "异议触发及时核实、听取意见、依法处理三项要求。分别输出义务触发与触发后履行。"
     scopeNote := "案外人身份本身不足。不判异议成立或处理结果。"
     externalFacts := ["利害关系、主管机关资格、针对查封、扣押、冻结、处置的异议、及时核实、听取意见、依法处理。"] },
   fun interest authority issue verified heard handled =>
     let raised := (issue .seal).or ((issue .seizure).or ((issue .freeze).or (issue .disposal)))
     if interest = .established ∧ authority = .established then
       (raised, FactStatus.all [raised, verified, heard, handled])
     else (.undetermined, .undetermined)⟩

theorem objection_iff (i a : FactStatus) (o : Dispute → FactStatus) (v h d : FactStatus) :
    (objection.expected i a o v h d).2 = .established ↔
      i = .established ∧ a = .established ∧
      (∃ k ∈ subjects.expected, o k = .established) ∧ v = .established ∧
      h = .established ∧ d = .established := by
  simp only [objection]
  split <;> simp [subjects, either, FactStatus.all, FactStatus.and_eq_established_iff] <;> grind

/-- 处理后对该处理不服。未处理却记载对该处理不服，保留未决。 -/
@[legal_model] def recourse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 49 "2"
        "公安机关、人民检察院、人民法院对涉案财物作出处理后，利害关系人对处理不服的，可以提出申诉或者控告。"
     methods := [.literal]
     conclusion := "本款机关已处理且利害关系人对处理不服，可以申诉或者控告。未把先提异议作为额外条件。"
     scopeNote := "不核申诉或控告能否获得支持。主体未核定及处理事实矛盾时待定。"
     externalFacts := ["利害关系、作出处理的机关资格、处理事实、对该处理不服。"] },
   fun interest authority handled dissatisfied =>
     if interest = .established ∧ authority = .established then
       if handled = .negated ∧ dissatisfied = .established then .undetermined
       else handled.and dissatisfied
     else .undetermined⟩

theorem recourse_iff (i a d u : FactStatus) :
    recourse.expected i a d u = .established ↔
      i = .established ∧ a = .established ∧ d = .established ∧ u = .established := by
  simp only [recourse]
  (repeat' first | split) <;> simp [FactStatus.and_eq_established_iff] <;> grind

theorem inconsistent_record (i a : FactStatus) :
    recourse.expected i a .negated .established = .undetermined := by simp [recourse]

/-- 即使未提出前款异议，只要已经处理且不服，后款救济仍可成立。 -/
theorem separate_remedies (v h : FactStatus) :
    (objection.expected .established .established (fun _ => .negated) v h .established).1 = .negated ∧
    recourse.expected .established .established .established .established = .established := by
  exact ⟨rfl, rfl⟩

-- 防止法源定位漂移，特别是同条不同款及节录与正文之间的错配。
example :
    [means.reading.source, evil.reading.source, organized.reading.source,
     online.reading.source, campusDuties.reading.source, targets.reading.source,
     management.reading.source, ceiling.reading.source, reporting.reading.source,
     recovery.reading.source, subjects.reading.source, objection.reading.source,
     recourse.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(2, "2"), (2, "2"), (2, "1"), (23, "1"), (11, "2"), (15, "2"), (15, "2"),
     (19, "1"), (19, "1"), (45, "3"), (49, "1"), (49, "1"), (49, "2")] := by decide

end CnLaw.Semantics.AntiOrganizedCrime.Prevention

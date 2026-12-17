import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国学前教育法》幼儿园举办、用人与运行责任
2024-11-08 通过，2025-06-01 施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html
第34、35条查举办与资本行为，第41、44条查人员，第59、69条查教学与收费，
第79条衔接其中三项。逐案核同一主体和事项，缺证或证据冲突的单项记未定。
-/

namespace CnLaw.Semantics.Administrative.Preschool.Operation
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的确证条件"]
private theorem denied (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "按索引表汇总三值析取，空表无命中"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) :=
  xs.foldr (fun x acc => (f x).or acc) FactStatus.negated

/-- 第34条第1款的经费与资产来源，允许混合使用。 -/
@[legal_model, legal_non_action] inductive Resource where
  | fiscal | state | collective | donated
  deriving DecidableEq, Repr

@[legal_model] def resources : LegalModel (List Resource) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 34 "1"
       "财政性经费、国有资产、集体资产或者捐赠资产"
     methods := [.literal]
     conclusion := "按原文分列各类，逐类核实。"
     scopeNote := "第34条第1款的经费与资产来源，允许混合使用。"
     externalFacts := ["各项事实须分别查证。"] },
   [.fiscal, .state, .collective, .donated]⟩

@[legal_model] def resourcesMapping : LegalModel.EnumerationMapping resources :=
  { entries := [("财政性经费", [.fiscal]),
                ("国有资产", [.state]),
                ("集体资产", [.collective]),
                ("捐赠资产", [.donated])] }

@[legal_model] def sponsorship : LegalModel (FactStatus → FactStatus → FactStatus → (Resource → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 34 "1"
       "任何单位和个人不得利用财政性经费、国有资产、集体资产或者捐赠资产举办或者参与举办营利性民办幼儿园。"
     methods := [.literal]
     conclusion := "举办与参与举办择一，利用任一列明来源即满足资金要件。"
     scopeNote := "任何单位或个人，限营利性民办幼儿园。"
     externalFacts := ["目标园性质、举办或参与事实、各项实际使用情况。"] },
   fun profit runs joins uses =>
     profit.and ((runs.or joins).and (anyOf resources.expected uses))⟩

theorem sponsorship_iff (p r j : FactStatus) (u : Resource → FactStatus) :
    sponsorship.expected p r j u = .established ↔
      p = .established ∧ (r = .established ∨ j = .established) ∧
      (u .fiscal = .established ∨ u .state = .established ∨
       u .collective = .established ∨ u .donated = .established) := by
  simp [sponsorship, resources, anyOf, FactStatus.and_eq_established_iff, either]

/-- 社会资本控制禁令的两类对象。 -/
@[legal_model, legal_non_action] inductive Target where
  | publicGarden | nonprofit
  deriving DecidableEq, Repr

@[legal_model] def targets : LegalModel (List Target) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 35 "1"
       "公办幼儿园、非营利性民办幼儿园"
     methods := [.literal]
     conclusion := "按原文分列各类，逐类核实。"
     scopeNote := "社会资本控制禁令的两类对象。"
     externalFacts := ["各项事实须分别查证。"] },
   [.publicGarden, .nonprofit]⟩

@[legal_model] def targetsMapping : LegalModel.EnumerationMapping targets :=
  { entries := [("公办幼儿园", [.publicGarden]),
                ("非营利性民办幼儿园", [.nonprofit])] }

/-- 核对同一目标园，两个互斥类别不能同时成立。 -/
@[legal_model] def control : LegalModel (FactStatus → (Target → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 35 "1"
       "社会资本不得通过兼并收购等方式控制公办幼儿园、非营利性民办幼儿园。"
     methods := [.literal]
     conclusion := "社会资本通过兼并收购等方式形成控制才命中，方式不限于兼并收购。"
     scopeNote := "同一时点两种园别同时确认为真则输入冲突，保留未决。"
     externalFacts := ["社会资本身份、所列两类园别、是否形成控制。"] },
   fun social kind controls =>
     if kind .publicGarden = .established ∧ kind .nonprofit = .established then .undetermined
     else social.and ((anyOf targets.expected kind).and controls)⟩

theorem control_iff (s c : FactStatus) (k : Target → FactStatus) :
    control.expected s k c = .established ↔
      ¬(k .publicGarden = .established ∧ k .nonprofit = .established) ∧
      s = .established ∧ (k .publicGarden = .established ∨ k .nonprofit = .established) ∧
      c = .established := by
  simp only [control, targets, anyOf, List.foldr]
  split <;> simp_all [FactStatus.and_eq_established_iff, either]

theorem conflicting_kind (s c : FactStatus) :
    control.expected s (fun _ => .established) c = .undetermined := rfl

@[legal_model] def listing : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 35 "2"
       "幼儿园不得直接或者间接作为企业资产在境内外上市。"
     methods := [.literal]
     conclusion := "直接和间接上市分别足够。"
     scopeNote := "境内外任何幼儿园，均须作为企业资产。"
     externalFacts := ["两种上市事实。"] },
   fun direct indirect => direct.or indirect⟩

@[legal_model] def investment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 35 "2"
       "上市公司不得通过股票市场融资投资营利性民办幼儿园，不得通过发行股份或者支付现金等方式购买营利性民办幼儿园资产。"
     methods := [.literal]
     conclusion := "股票市场融资限定投资分支，购买资产另列，方式开放。"
     scopeNote := "限上市公司对营利性民办幼儿园的交易，不概括禁止一切融资。"
     externalFacts := ["主体与目标性质、是否以股票市场融资投资、是否购买该园资产。"] },
   fun listed profit funded purchase => listed.and (profit.and (funded.or purchase))⟩

theorem purchase_independent (l p f : FactStatus) :
    investment.expected l p f .established = .established ↔
      l = .established ∧ p = .established := by
  simp [investment, FactStatus.and_eq_established_iff, either]

theorem listing_iff (d i : FactStatus) :
    listing.expected d i = .established ↔ d = .established ∨ i = .established :=
  either d i

example : investment.expected .established .established .negated .negated = .negated := rfl

example : investment.expected .established .established .established .negated = .established := rfl

@[legal_model] def staffing : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 41 "1"
       "幼儿园及其举办者应当按照相关标准配足配齐教师和其他工作人员。"
     methods := [.literal]
     conclusion := "两类均达标才配齐，任一不足即有缺口。"
     scopeNote := "核幼儿园及其举办者的配备缺口，不自行设班级人数。"
     externalFacts := ["分别按适用标准核实教师与其他工作人员是否配足配齐。"] },
   fun teachers staff => teachers.not.or staff.not⟩

theorem staffing_gap (t s : FactStatus) :
    staffing.expected t s = .established ↔ t = .negated ∨ s = .negated := by
  simp only [staffing, either, denied]

/-- 查询的违法犯罪记录明列例示，其他同类记录另核。 -/
@[legal_model, legal_non_action] inductive RecordKind where
  | abuse | assault | harassment | trafficking | violence | drugs | gambling
  deriving DecidableEq, Repr

@[legal_model] def records : LegalModel (List RecordKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 44 "1"
       "虐待、性侵害、性骚扰、拐卖、暴力伤害、吸毒、赌博"
     methods := [.literal]
     conclusion := "按原文分列各类，逐类核实。"
     scopeNote := "查询的违法犯罪记录明列例示，其他同类记录另核。"
     externalFacts := ["各项事实须分别查证。"] },
   [.abuse, .assault, .harassment, .trafficking, .violence, .drugs, .gambling]⟩

@[legal_model] def recordsMapping : LegalModel.EnumerationMapping records :=
  { entries := [("虐待", [.abuse]),
                ("性侵害", [.assault]),
                ("性骚扰", [.harassment]),
                ("拐卖", [.trafficking]),
                ("暴力伤害", [.violence]),
                ("吸毒", [.drugs]),
                ("赌博", [.gambling])] }

/-- 每项指已发现相应记录。开放范围另有同类记录与其他危险情形两个入口。 -/
@[legal_model] structure Findings where
  found : RecordKind → FactStatus
  furtherRecord : FactStatus
  otherDanger : FactStatus

@[legal_model] def hiring : LegalModel (FactStatus → Findings → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 44 "1"
       "幼儿园聘任（聘用）园长、教师、保育员、卫生保健人员、安全保卫人员和其他工作人员时，应当向教育、公安等有关部门查询应聘者是否具有虐待、性侵害、性骚扰、拐卖、暴力伤害、吸毒、赌博等违法犯罪记录；发现其有前述行为记录，或者有酗酒、严重违反师德师风行为等其他可能危害儿童身心安全情形的，不得聘任（聘用）。"
     methods := [.literal]
     conclusion := "聘用时查询遗漏与发现危险后的禁聘分列，不能以查询代替禁聘。"
     scopeNote := "幼儿园聘用任何列明岗位及其他工作人员，其他危险包括酗酒、严重违反师德师风等。"
     externalFacts := ["是否已向教育、公安等有关部门完成规定查询、发现的记录及其他危险。"] },
   fun queried x => (queried.not,
     (anyOf records.expected x.found).or (x.furtherRecord.or x.otherDanger))⟩

theorem bar_iff (q : FactStatus) (x : Findings) :
    (hiring.expected q x).2 = .established ↔
      (x.found .abuse = .established ∨ x.found .assault = .established ∨
       x.found .harassment = .established ∨ x.found .trafficking = .established ∨
       x.found .violence = .established ∨ x.found .drugs = .established ∨
       x.found .gambling = .established) ∨
      x.furtherRecord = .established ∨ x.otherDanger = .established := by
  simp [hiring, records, anyOf, either]

theorem query_separate (x : Findings) :
    (hiring.expected .negated x).1 = .established ∧
    (hiring.expected .undetermined x).1 = .undetermined ∧
    (hiring.expected .established { x with otherDanger := .established }).2 = .established := by
  simp [hiring, either, FactStatus.not]

/-- 第一项是园方三项义务有无遗漏，第二项是县级教育行政部门可列名的事实依据。 -/
@[legal_model] def serving : LegalModel (Findings → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 44 "2"
       "幼儿园发现在岗人员有前款规定可能危害儿童身心安全情形的，应当立即停止其工作，依法与其解除聘用合同或者劳动合同，并向县级人民政府教育行政部门进行报告；县级人民政府教育行政部门可以将其纳入从业禁止人员名单。"
     methods := [.literal, .systematic]
     supporting := [⟨hiring.reading.source, .relatedProvision, "复用前款危险情形，不以聘用查询为前提。"⟩]
     conclusion := "发现前款情形须立即停工、依法解约并报告，列名为可以。"
     scopeNote := "仅核在岗人员，不判断是否已实际列名。"
     externalFacts := ["已发现情形及立即停工、依法解约、向县级教育行政部门报告的履行情况。"] },
   fun x stop terminate report =>
     let danger := (hiring.expected .undetermined x).2
     (danger.and (stop.not.or (terminate.not.or report.not)), danger)⟩

theorem report_still_required (x : Findings) (h : x.otherDanger = .established) :
    serving.expected x .established .established .negated = (.established, .established) ∧
    serving.expected x .established .established .established = (.negated, .established) := by
  have d := (bar_iff .undetermined x).2 (.inr (.inr h))
  simp only [serving, d]
  decide

@[legal_model] def teaching : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 59 "2"
       "幼儿园不得采用小学化的教育方式，不得教授小学阶段的课程，防止保育和教育活动小学化。"
     methods := [.literal]
     conclusion := "方式和课程为独立禁令。"
     scopeNote := "仅核幼儿园，不套用其他机构培训时长。"
     externalFacts := ["教育方式与课程性质。"] },
   fun methods courses => methods.or courses⟩

theorem teaching_iff (m c : FactStatus) :
    teaching.expected m c = .established ↔ m = .established ∨ c = .established :=
  either m c

/-- 向家长公示的明列内容，其他应公示事项另核。 -/
@[legal_model, legal_non_action] inductive Notice where
  | items | rates | services | refunds
  deriving DecidableEq, Repr

@[legal_model] def notices : LegalModel (List Notice) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 69 "2"
       "收费项目和标准、服务内容、退费规则"
     methods := [.literal]
     conclusion := "按原文分列各类，逐类核实。"
     scopeNote := "向家长公示的明列内容，其他应公示事项另核。"
     externalFacts := ["各项事实须分别查证。"] },
   [.items, .rates, .services, .refunds]⟩

@[legal_model] def noticesMapping : LegalModel.EnumerationMapping notices :=
  { entries := [("收费项目", [.items]),
                ("标准", [.rates]),
                ("服务内容", [.services]),
                ("退费规则", [.refunds])] }

@[legal_model] def disclosure : LegalModel ((Notice → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 69 "2"
       "幼儿园应当执行收费公示制度，收费项目和标准、服务内容、退费规则等应当向家长公示，接受社会监督。"
     methods := [.literal]
     conclusion := "向家长公示的明列事项均不可缺，等字所及其他事项另核。"
     scopeNote := "仅核公示内容，不据此计算退费或推定违规收费。"
     externalFacts := ["每项是否已公示，其他适用事项是否全部公示，无其他要求时后者满足。"] },
   fun shown rest => (FactStatus.all (notices.expected.map shown)).and rest⟩

theorem disclosure_iff (s : Notice → FactStatus) (r : FactStatus) :
    disclosure.expected s r = .established ↔
      (s .items = .established ∧ s .rates = .established ∧
       s .services = .established ∧ s .refunds = .established) ∧ r = .established := by
  simp [disclosure, notices, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def fees : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 69 "3"
       "幼儿园不得违反有关规定收取费用"
     methods := [.literal]
     conclusion := "收费事实与违反适用规定须同时查明。"
     scopeNote := "核同一笔收费，公示缺项本身不替代违规性认定。"
     externalFacts := ["是否收取、收费安排是否违反有关规定。"] },
   fun collected contrary => collected.and contrary⟩

theorem disclosure_and_collection (c : FactStatus) :
    disclosure.expected (fun n => if n = .refunds then .negated else .established)
      .established = .negated ∧ fees.expected .established c = c := by
  cases c <;> decide

/-- 同一园、同一审查事项，依次输入两类教学事实、两类人员达标事实、收费及其违规性。 -/
@[legal_model] structure Conduct where
  primaryMethods : FactStatus
  primaryCourses : FactStatus
  teachersReady : FactStatus
  staffReady : FactStatus
  collected : FactStatus
  contrary : FactStatus

@[legal_model] def grounds : LegalModel (Conduct → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 79 "1"
       "幼儿园有下列情形之一的，由县级以上地方人民政府教育等有关部门按照职责分工责令限期改正，并予以警告；有违法所得的，退还所收费用后没收违法所得；情节严重的，责令停止招生、吊销办学许可证："
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_080", "2025-06-01"⟩ 79 "1.5"
       "（五）采用小学化的教育方式或者教授小学阶段的课程；", .relatedProvision, "教学方式或课程。"⟩,
       ⟨.inEdition ⟨"cn_04_080", "2025-06-01"⟩ 79 "1.7"
       "（七）未按照规定配备幼儿园教师或者其他工作人员；", .relatedProvision, "教师或其他工作人员。"⟩,
       ⟨.inEdition ⟨"cn_04_080", "2025-06-01"⟩ 79 "1.8"
       "（八）违反规定收取费用；", .relatedProvision, "违规收费。"⟩,
       ⟨teaching.reading.source, .relatedProvision, "两类教学禁令。"⟩,
       ⟨staffing.reading.source, .relatedProvision, "按标准配备。"⟩,
       ⟨fees.reading.source, .relatedProvision, "收费禁令。"⟩]
     conclusion := "三个选定事项任一成立即有责令限期改正并警告的依据。"
     scopeNote := "只判断第五、七、八项，不排除其他项，配备缺口须归于园方。"
     externalFacts := ["园方教学、人员配备及收费事实。"] },
   fun x => (teaching.expected x.primaryMethods x.primaryCourses).or
     ((staffing.expected x.teachersReady x.staffReady).or
       (fees.expected x.collected x.contrary))⟩

theorem grounds_iff (x : Conduct) :
    grounds.expected x = .established ↔
      (x.primaryMethods = .established ∨ x.primaryCourses = .established) ∨
      (x.teachersReady = .negated ∨ x.staffReady = .negated) ∨
      (x.collected = .established ∧ x.contrary = .established) := by
  simp only [grounds, either, teaching_iff, staffing_gap, fees, FactStatus.and_eq_established_iff]

/-- 按所选事项分别给出改正并警告、退费后没收、停招及吊证的触发情况。 -/
@[legal_model] structure Effects where
  correctionAndWarning : FactStatus
  refundThenConfiscate : FactStatus
  stopAndRevoke : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def effects : LegalModel (FactStatus → Conduct → FactStatus → FactStatus → Effects) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 79 "1"
       "幼儿园有下列情形之一的，由县级以上地方人民政府教育等有关部门按照职责分工责令限期改正，并予以警告；有违法所得的，退还所收费用后没收违法所得；情节严重的，责令停止招生、吊销办学许可证："
     methods := [.literal, .systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "限定三项事由。"⟩]
     conclusion := "有违法所得与情节严重分别追加后果，互不替代。"
     scopeNote := "仅核幼儿园，主体不符或未定时不作处理判断，不判定实际处罚。"
     externalFacts := ["主体、选定事项、对应违法所得及严重程度。"] },
   fun garden x gain serious =>
     if garden = .established then
       let g := grounds.expected x
       ⟨g, g.and gain, g.and serious⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem subject_pending (k : FactStatus) (x : Conduct) (g s : FactStatus)
    (h : k ≠ .established) :
    effects.expected k x g s = ⟨.undetermined, .undetermined, .undetermined⟩ := by
  simp [effects, h]

theorem consequences (x : Conduct) (g s : FactStatus) (h : grounds.expected x = .established) :
    effects.expected .established x g s = ⟨.established, g, s⟩ := by
  simp [effects, h, FactStatus.established_and]

theorem shortfall_alone (x : Conduct) (g s : FactStatus) :
    effects.expected .established { x with staffReady := .negated } g s =
      ⟨.established, g, s⟩ := by
  apply consequences
  exact (grounds_iff _).2 (.inr (.inl (.inr rfl)))

/-- 已进入有违法所得的处理分支。序号同轴，先后不明用缺证，不把同日当作同时。 -/
@[legal_model] def sequenceCheck : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 79 "1"
       "有违法所得的，退还所收费用后没收违法所得"
     methods := [.literal]
     conclusion := "退还完成须严格早于没收。"
     scopeNote := "仅查两事件顺序，不计算金额或从缺证推定尚未退还。"
     externalFacts := ["退还完成与没收的事件序号，缺任一或顺序不明则缺证。"] },
   fun events => match events with
     | none => .undetermined
     | some (refund, confiscate) => FactStatus.ofBool (decide (refund < confiscate))⟩

theorem sequence_iff (e : Option (Nat × Nat)) :
    sequenceCheck.expected e = .established ↔
      ∃ r c, e = some (r, c) ∧ r < c := by
  rcases e with _ | ⟨r,c⟩
  · simp [sequenceCheck]
  · constructor
    · intro he
      refine ⟨r, c, rfl, ?_⟩
      apply Classical.byContradiction
      intro h
      simp [sequenceCheck, h, FactStatus.ofBool] at he
    · rintro ⟨a,b,h,lt⟩
      cases h
      simp [sequenceCheck, lt, FactStatus.ofBool]

theorem evidence_iff (e : Option (Nat × Nat)) :
    sequenceCheck.expected e = .undetermined ↔ e = none := by
  rcases e with _ | ⟨r,c⟩
  · simp [sequenceCheck]
  · by_cases h : r < c <;> simp [sequenceCheck, h, FactStatus.ofBool]

theorem order_boundary (n : Nat) :
    sequenceCheck.expected (some (n+1,n)) = .negated ∧
    sequenceCheck.expected (some (n,n)) = .negated ∧
    sequenceCheck.expected (some (n,n+1)) = .established := by
  have h : ¬n+1 < n := by omega
  simp [sequenceCheck, FactStatus.ofBool, h]

@[legal_model] def placement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 79 "2"
       "依照前款规定被吊销办学许可证的幼儿园，应当妥善安置在园儿童。"
     methods := [.literal]
     conclusion := "依前款实际被吊证才据此核查妥善安置义务的遗漏。"
     scopeNote := "只核在园儿童，不由严重程度推定已吊证。"
     externalFacts := ["前款吊证事实、在园儿童是否已妥善安置。"] },
   fun revoked placed => revoked.and placed.not⟩

theorem revocation_distinct (x : Conduct) (g : FactStatus)
    (h : grounds.expected x = .established) :
    (effects.expected .established x g .established).stopAndRevoke = .established ∧
    placement.expected .undetermined .negated = .undetermined ∧
    placement.expected .established .negated = .established ∧
    placement.expected .established .established = .negated := by
  rw [consequences x g .established h]
  exact ⟨rfl, rfl, rfl, rfl⟩

example : serving.expected ⟨fun _ => .negated, .established, .negated⟩
    .negated .established .established = (.established, .established) := rfl

example : serving.expected ⟨fun _ => .negated, .negated, .established⟩
    .established .negated .established = (.established, .established) := rfl

example : effects.expected .established
    ⟨.negated, .undetermined, .established, .established, .negated, .negated⟩
    .negated .established = ⟨.undetermined, .negated, .undetermined⟩ := rfl

-- 条号移位不会改变计算结果，另核主引与责任条款各项的定位。
example :
    [resources.reading.source, sponsorship.reading.source, targets.reading.source,
     control.reading.source, listing.reading.source, investment.reading.source,
     staffing.reading.source, records.reading.source, hiring.reading.source,
     serving.reading.source, teaching.reading.source, notices.reading.source,
     disclosure.reading.source, fees.reading.source, grounds.reading.source,
     effects.reading.source, sequenceCheck.reading.source, placement.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(34,"1"), (34,"1"), (35,"1"), (35,"1"), (35,"2"), (35,"2"),
     (41,"1"), (44,"1"), (44,"1"), (44,"2"), (59,"2"), (69,"2"),
     (69,"2"), (69,"3"), (79,"1"), (79,"1"), (79,"1"), (79,"2")] := rfl

example : placement.reading.source.quotation =
    "依照前款规定被吊销办学许可证的幼儿园，应当妥善安置在园儿童。" := rfl

example : grounds.reading.supporting.map
    (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(79,"1.5"), (79,"1.7"), (79,"1.8"), (59,"2"), (41,"1"), (69,"3")] := rfl

end CnLaw.Semantics.Administrative.Preschool.Operation

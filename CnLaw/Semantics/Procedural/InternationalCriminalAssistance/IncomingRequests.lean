import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国际刑事司法协助法》外国请求的审查与后续处理
2018-10-26 通过并施行。第4、13至16、44、53、54、56条选段。
https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3517145.html

每次核同一请求和同一事项。事实未查明或证据相互抵触用未定。
分别报告禁止、许可和程序义务的触发条件，不能由其中一项推定最终决定。
-/
namespace CnLaw.Semantics.InternationalCriminalAssistance.IncomingRequests
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的成立条件"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-- 第4条第2款的实体禁限。损害由外部按该款所列利益核定。 -/
@[legal_model] def prohibited : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 4 "2"
       "国际刑事司法协助不得损害中华人民共和国的主权、安全和社会公共利益，不得违反中华人民共和国法律的基本原则。"
     methods := [.literal]
     conclusion := "损害所列利益或违反基本原则，任一成立即触及禁止。"
     scopeNote := "不直接确定拒绝范围或处理机关。" },
   fun harm breach => harm.or breach⟩

theorem substantive_bar (h b : FactStatus) :
    prohibited.expected h b = .established ↔ h = .established ∨ b = .established :=
  either h b

@[legal_model, legal_non_action] inductive ForeignParty where
  | institution | organization | individual
  deriving DecidableEq

@[legal_model] def parties : LegalModel (List ForeignParty) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 4 "3" "外国机构、组织和个人"
     methods := [.literal]
     conclusion := "外国限定三类主体。"
     scopeNote := "限境内刑事诉讼活动一侧。" },
   [.institution, .organization, .individual]⟩

@[legal_model] def partyTerms : LegalModel.EnumerationMapping parties where
  entries := [("外国机构", [.institution]), ("组织", [.organization]), ("个人", [.individual])]

/-- none 包括非该类主体。活动范围和是否取得主管机关同意分别核实。 -/
@[legal_model] def domesticBar :
    LegalModel (Option ForeignParty → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 4 "3"
       "非经中华人民共和国主管机关同意，外国机构、组织和个人不得在中华人民共和国境内进行本法规定的刑事诉讼活动"
     methods := [.literal]
     conclusion := "在境内进行本法规定的活动且未经同意，触发禁止。"
     scopeNote := "不推定同意即可实施，也不判断境内主体对外提供材料。" },
   fun actor inside covered consent =>
     match actor with
     | none => .undetermined
     | some a => if a ∈ parties.expected then FactStatus.all [inside, covered, consent.not]
                 else .undetermined⟩

theorem domestic_limits (a : ForeignParty) (i c s : FactStatus) :
    (domesticBar.expected (some a) i c s = .established ↔
      i = .established ∧ c = .established ∧ s = .negated) ∧
    domesticBar.expected none i c s = .undetermined := by
  cases a <;> simp [domesticBar, parties, FactStatus.all, FactStatus.and_eq_established_iff, negative]

/-! ## 第13条：条约未规定内容与没有条约的区别 -/

@[legal_model, legal_non_action] inductive Detail where
  | agency | caseFacts | law | purpose | link | deadline | other
  deriving DecidableEq

@[legal_model] def details : LegalModel (List Detail) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "1"
       "外国向中华人民共和国提出刑事司法协助请求的，应当依照刑事司法协助条约的规定提出请求书。没有条约或者条约没有规定的,应当在请求书中载明下列事项并附相关材料"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "1.1"
         "请求机关的名称", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "1.2"
         "案件性质、涉案人员基本信息及犯罪事实", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "1.3"
         "本案适用的法律规定", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "1.4"
         "请求的事项和目的", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "1.5"
         "请求的事项与案件之间的关联性", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "1.6"
         "希望请求得以执行的期限", .relatedProvision, "第6项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "1.7"
         "其他必要的信息或者附加的要求", .relatedProvision, "第7项。"⟩]
     conclusion := "缺少适用的条约内容规定时七项均须核对。"
     scopeNote := "各项按整项核实，第七项按实际所需核实。" },
   [.agency, .caseFacts, .law, .purpose, .link, .deadline, .other]⟩

@[legal_model] def detailsTerms : LegalModel.EnumerationMapping details where
  entries := [
    ("请求机关的名称", [.agency]),
    ("案件性质、涉案人员基本信息及犯罪事实", [.caseFacts]),
    ("本案适用的法律规定", [.law]),
    ("请求的事项和目的", [.purpose]),
    ("请求的事项与案件之间的关联性", [.link]),
    ("希望请求得以执行的期限", [.deadline]),
    ("其他必要的信息或者附加的要求", [.other])]

/-- 有条约时才查询其内容规定。条约沉默仍不触发无条约时的承诺要求。 -/
@[legal_model] structure Papers where
  treaty : FactStatus
  prescribesContent : FactStatus
  treatyContentMet : FactStatus
  includesDetail : Detail → FactStatus
  materials : FactStatus
  reciprocity : FactStatus

@[legal_model] def filing : LegalModel (Papers → FactStatus) :=
  ⟨{ source := details.reading.source
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "2"
       "在没有刑事司法协助条约的情况下,请求国应当作出互惠的承诺。", .relatedProvision, "互惠承诺另有触发条件。"⟩]
     conclusion := "有约从约，未规定内容时查七项和材料，无约时再查承诺。"
     scopeNote := "只核前两款，条约状态未核时不选路径。"
     externalFacts := ["条约适用及依约符合情况、完整事项、附件及承诺。"] },
   fun f =>
     let fallback := (FactStatus.all (details.expected.map f.includesDetail)).and f.materials
     match f.treaty with
     | .negated => fallback.and f.reciprocity
     | .established => match f.prescribesContent with
       | .established => f.treatyContentMet
       | .negated => fallback
       | .undetermined => .undetermined
     | .undetermined => .undetermined⟩

theorem no_treaty_iff (f : Papers) (h : f.treaty = .negated) :
    filing.expected f = .established ↔
      ((∀ i, f.includesDetail i = .established) ∧ f.materials = .established) ∧
        f.reciprocity = .established := by
  simp only [filing, h, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
  have mem (i : Detail) : i ∈ details.expected := by cases i <;> decide
  simp [mem]

theorem silent_treaty (f : Papers) (h : ∀ i, f.includesDetail i = .established)
    (m : f.materials = .established) (r : f.reciprocity = .negated) :
    filing.expected { f with treaty := .established, prescribesContent := .negated } = .established ∧
    filing.expected { f with treaty := .negated } = .negated := by
  simp [filing, details, h, m, r, FactStatus.all, FactStatus.and]

/-- 特别语言安排已依法选用时，另核该安排的履行。 -/
@[legal_model] def language :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 13 "3" "请求书及所附材料应当附有中文译文。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 3 "3"
       "对于请求书的签署机关、请求书及所附材料的语言文字、有关办理期限和具体程序等事项，在不违反中华人民共和国法律的基本原则的情况下，可以按照刑事司法协助条约规定或者双方协商办理。", .relatedProvision, "语言文字可另按条约或双方协商办理。"⟩]
     conclusion := "一般要求覆盖请求书和附件。依法选用特别安排时按其核验。"
     scopeNote := "仅核语言。"
     externalFacts := ["是否已有不违反基本原则且实际采用的安排、履行情况、两部分中文译文。"] },
   fun special complied request attachments =>
     match special with
     | .established => complied
     | .negated => request.and attachments
     | .undetermined => .undetermined⟩

theorem translation_paths (s x r a : FactStatus) :
    language.expected s x r a = .established ↔
      (s = .established ∧ x = .established) ∨
      (s = .negated ∧ r = .established ∧ a = .established) := by
  cases s <;> simp [language, FactStatus.and_eq_established_iff]

/-! ## 第14至16条：拒绝事由、形式审查与实质处理 -/

@[legal_model, legal_non_action] inductive Ground where
  | notCriminal | domesticCase | political | pureMilitary | discrimination | noLink | other
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 14 "1"
       "外国向中华人民共和国提出的刑事司法协助请求,有下列情形之一的,可以拒绝提供协助"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 14 "1.1"
         "根据中华人民共和国法律,请求针对的行为不构成犯罪", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 14 "1.2"
         "在收到请求时,在中华人民共和国境内对于请求针对的犯罪正在进行调查、侦查、起诉、审判，已经作出生效判决，终止刑事诉讼程序，或者犯罪已过追诉时效期限", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 14 "1.3"
         "请求针对的犯罪属于政治犯罪", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 14 "1.4"
         "请求针对的犯罪纯属军事犯罪", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 14 "1.5"
         "请求的目的是基于种族、民族、宗教、国籍、性别、政治见解或者身份等方面的原因而进行调查、侦查、起诉、审判、执行刑罚，或者当事人可能由于上述原因受到不公正待遇", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 14 "1.6"
         "请求的事项与请求协助的案件之间缺乏实质性联系", .relatedProvision, "第6项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 14 "1.7"
         "其他可以拒绝的情形", .relatedProvision, "第7项。"⟩]
     conclusion := "各项独立，末项保留开放判断。"
     scopeNote := "第二项按收到时核定，第五项包括歧视目的或不公待遇风险。" },
   [.notCriminal, .domesticCase, .political, .pureMilitary, .discrimination, .noLink, .other]⟩

@[legal_model] def groundsTerms : LegalModel.EnumerationMapping grounds where
  entries := [
    ("根据中华人民共和国法律,请求针对的行为不构成犯罪", [.notCriminal]),
    ("在中华人民共和国境内对于请求针对的犯罪", [.domesticCase]),
    ("请求针对的犯罪属于政治犯罪", [.political]),
    ("请求针对的犯罪纯属军事犯罪", [.pureMilitary]),
    ("请求的目的是基于种族、民族、宗教、国籍、性别、政治见解或者身份等方面的原因", [.discrimination]),
    ("请求的事项与请求协助的案件之间缺乏实质性联系", [.noLink]),
    ("其他可以拒绝的情形", [.other])]


/-- 各项内部分支按原文展开。其他可拒绝情形须有独立依据。 -/
@[legal_model] structure RefusalFacts where
  notCriminalInChina : FactStatus
  pendingAtReceipt : FactStatus
  finalJudgment : FactStatus
  terminated : FactStatus
  timeBarred : FactStatus
  political : FactStatus
  purelyMilitary : FactStatus
  discriminatoryPurpose : FactStatus
  unfairRiskOnSameGrounds : FactStatus
  lacksSubstantialLink : FactStatus
  otherGround : FactStatus

@[legal_model] def mayRefuse : LegalModel (RefusalFacts → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     conclusion := "任一项成立即有裁量依据，不能自动推出必须拒绝。"
     scopeNote := "仅核外国来请。第二项各事实均按收件时的境内情况核定。"
     externalFacts := ["行为定性、同案程序与时效、歧视原因和风险、实质关联及其他依据。"] },
   fun f =>
     let test : Ground → FactStatus
       | .notCriminal => f.notCriminalInChina
       | .domesticCase => f.pendingAtReceipt.or
           (f.finalJudgment.or (f.terminated.or f.timeBarred))
       | .political => f.political
       | .pureMilitary => f.purelyMilitary
       | .discrimination => f.discriminatoryPurpose.or f.unfairRiskOnSameGrounds
       | .noLink => f.lacksSubstantialLink
       | .other => f.otherGround
     (grounds.expected.map test).foldr FactStatus.or .negated⟩

theorem discretion_iff (f : RefusalFacts) :
    mayRefuse.expected f = .established ↔
      f.notCriminalInChina = .established ∨ f.pendingAtReceipt = .established ∨
      f.finalJudgment = .established ∨ f.terminated = .established ∨
      f.timeBarred = .established ∨ f.political = .established ∨
      f.purelyMilitary = .established ∨ f.discriminatoryPurpose = .established ∨
      f.unfairRiskOnSameGrounds = .established ∨ f.lacksSubstantialLink = .established ∨
      f.otherGround = .established := by
  simp [mayRefuse, grounds, either, or_assoc]

/-- 已收件。分别给出转交、可要求补充或重提、可直接拒绝的依据。 -/
@[legal_model] def intake :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 15 "1"
       "对外联系机关收到外国提出的刑事司法协助请求,应当对请求书及所附材料进行审查。对于请求书形式和内容符合要求的，应当按照职责分工，将请求书及所附材料转交有关主管机关处理；对于请求书形式和内容不符合要求的,可以要求请求国补充材料或者重新提出请求。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 15 "2"
       "对于刑事司法协助请求明显损害中华人民共和国的主权、安全和社会公共利益的，对外联系机关可以直接拒绝协助。", .relatedProvision, "直接拒绝须达明显损害。"⟩]
     conclusion := "对外联系机关分查形式与内容，另查明显损害。保留并存依据。"
     scopeNote := "不预测是否行使直接拒绝权，也不将转交视为同意。"
     externalFacts := ["形式、内容是否合规及损害是否明显。"] },
   fun form content manifest =>
     let ok := form.and content
     (ok, ok.not, manifest)⟩

theorem intake_routes (f c m : FactStatus) :
    (intake.expected f c m = (.established, .negated, m) ↔
      f = .established ∧ c = .established) ∧
    (intake.expected f c m = (.negated, .established, m) ↔
      f = .negated ∨ c = .negated) := by
  cases f <;> cases c <;> simp [intake, FactStatus.and, FactStatus.not]

/-- 形式和其他内容均合规时，仅改变所附材料的中文译文即可改变转交依据。 -/
theorem attachment_matters (f : Papers) (h : filing.expected f = .established)
    (m x : FactStatus) :
    let route := fun a => intake.expected .established
      ((filing.expected f).and (language.expected .negated x .established a)) m
    route .established = (.established, .negated, m) ∧
    route .negated = (.negated, .established, m) ∧
    route .undetermined = (.undetermined, .undetermined, m) := by
  simp only [h]
  exact ⟨rfl, rfl, rfl⟩

/-- 反例：资料合规仍可能有直接拒绝依据。 -/
example : intake.expected .established .established .established =
    (.established, .negated, .established) := by decide

/-- 主管机关已收转交件并审查。两项输入分别为依法认定应全部、部分拒绝。 -/
@[legal_model] def returnWithReasons : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 16 "1.2"
       "根据本法第四条、第十四条或者刑事司法协助条约的规定,认为应当全部或者部分拒绝协助的，将请求书及所附材料退回对外联系机关并说明理由"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 16 "1" "主管机关收到对外联系机关转交的刑事司法协助请求书及所附材料后,应当进行审查，并分别作出以下处理：", .relatedProvision, "审查主体和收件阶段。"⟩,
       ⟨prohibited.reading.source, .relatedProvision, "实体禁限。"⟩,
       ⟨grounds.reading.source, .relatedProvision, "拒绝裁量。"⟩]
     conclusion := "主管机关认为应拒绝时须退回并说明理由，部分拒绝亦然。"
     scopeNote := "同一范围的全部和部分结论冲突时待核。"
     externalFacts := ["依第四条、第十四条或适用条约作出的审查判断。"] },
   fun full partialOnly =>
     match full, partialOnly with
     | .established, .established => .undetermined
     | a, b => a.or b⟩

example : returnWithReasons.expected .established .established = .undetermined := by decide

theorem refusal_scope (a b : FactStatus) :
    returnWithReasons.expected a b = .established ↔
      (a = .established ∨ b = .established) ∧ ¬(a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

/-- 同一裁量事由不能填补主管机关尚未作出的判断。 -/
theorem discretion_without_decision (f : RefusalFacts) (h : f.purelyMilitary = .established) :
    mayRefuse.expected f = .established ∧
    returnWithReasons.expected .undetermined .undetermined = .undetermined ∧
    returnWithReasons.expected .negated .established = .established := by
  exact ⟨(discretion_iff f).2 (by simp [h]), rfl, rfl⟩

/-- 有附加条件时，核经对外联系机关提出后，能否进入附条件执行决定阶段。 -/
@[legal_model] def conditionalDecision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 16 "1.3"
       "对执行请求有保密要求或者有其他附加条件的,通过对外联系机关向外国提出，在外国接受条件并且作出书面保证后，决定附条件执行"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 16 "1"
       "主管机关收到对外联系机关转交的刑事司法协助请求书及所附材料后,应当进行审查，并分别作出以下处理：", .relatedProvision, "由主管机关审查决定。"⟩]
     conclusion := "经对外联系机关提出后，接受与书面保证缺一不可。"
     scopeNote := "限有保密要求或其他附加条件的事项。"
     externalFacts := ["是否按途径提出、提出后是否接受及作出书面保证。"] },
   fun routed accepted assured => FactStatus.all [routed, accepted, assured]⟩

theorem conditional_sequence (r a w : FactStatus) :
    conditionalDecision.expected r a w = .established ↔
      r = .established ∧ a = .established ∧ w = .established := by
  simp [conditionalDecision, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第44、53、54条：财物措施的后续处理 -/

/-- 期限届满与否按实际措施核定。第二个结果指经主管机关通知及时解除的义务。 -/
@[legal_model] def renewal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 44 "1"
       "查封、扣押、冻结的期限届满，外国需要继续查封、扣押、冻结相关涉案财物的,应当再次向对外联系机关提出请求。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 44 "2"
       "外国决定解除查封、扣押、冻结的，对外联系机关应当通过主管机关通知办案机关及时解除。", .relatedProvision, "解除另依外国决定。"⟩]
     conclusion := "届满仍需继续，外国须向对外联系机关再请。决定解除则走通知程序。"
     scopeNote := "不设统一期限，不推定续请获准。同一时点既需继续又决定解除，须查明最新意思。"
     externalFacts := ["同一查封、扣押或冻结是否期满、继续需要与解除决定。"] },
   fun expired needed released =>
     match needed, released with
     | .established, .established => (.undetermined, .undetermined)
     | _, _ => (expired.and needed, released)⟩

theorem renewal_boundary (e n r : FactStatus) :
    ((renewal.expected e n r).1 = .established ↔
      e = .established ∧ n = .established ∧ r ≠ .established) ∧
    ((renewal.expected e n r).2 = .established ↔
      r = .established ∧ n ≠ .established) ∧
    renewal.expected e .established .established = (.undetermined, .undetermined) := by
  cases e <;> cases n <;> cases r <;> decide

/-- 返还许可条件与已进入返还程序的费用扣除条件分别核对。 -/
@[legal_model] def restitution :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 53 "1" "外国请求返还违法所得及其他涉案财物，能够提供确实、充分的证据证明，主管机关经审查认为符合中华人民共和国法律规定的条件的，可以同意并安排有关办案机关执行。返还前，办案机关可以扣除执行请求产生的合理费用。"
     methods := [.literal]
     conclusion := "证据和主管机关审查均须满足。办案机关扣费限返还前因执行产生的合理费用。"
     scopeNote := "后项只核费用属性与时点，不授权在未同意返还时扣费。"
     externalFacts := ["证据确实充分、审查认为符合中国法、返还前时点、因执行发生、费用合理。"] },
   fun proof lawful beforeReturn caused reasonable =>
     (proof.and lawful, FactStatus.all [beforeReturn, caused, reasonable])⟩

theorem return_and_costs (p l b c r : FactStatus) :
    restitution.expected p l b c r = (.established, .established) ↔
      (p = .established ∧ l = .established) ∧
      (b = .established ∧ c = .established ∧ r = .established) := by
  simp [restitution, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 外国请求没收或返还时，分别核中方提出分享的主体和确定数额或比例的程序。 -/
@[legal_model] def sharing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 54 "1" "对于外国请求协助没收、返还违法所得及其他涉案财物的，可以由对外联系机关会同主管机关提出分享的请求。分享的数额或者比例，由对外联系机关会同主管机关与外国协商确定。"
     methods := [.literal]
     conclusion := "提出与协商均须对外联系机关会同主管机关，数额或比例还须与外国协商确定。"
     scopeNote := "分阶段核程序，不推导固定比例、付款义务或分配权。"
     externalFacts := ["提出时是否会同、协商时是否会同、是否与外国协商确定。"] },
   fun jointProposal jointNegotiation agreed => (jointProposal, jointNegotiation.and agreed)⟩

theorem proposal_without_terms (j a : FactStatus) :
    sharing.expected .established j a = (.established, .negated) ↔
      j = .negated ∨ a = .negated := by cases j <;> cases a <;> decide

theorem sharing_procedure (p j a : FactStatus) :
    sharing.expected p j a = (.established, .established) ↔
      p = .established ∧ j = .established ∧ a = .established := by
  simp [sharing, FactStatus.and_eq_established_iff]

/-! ## 第56条：向外国移管的必要条件与拒绝裁量 -/

@[legal_model, legal_non_action] inductive Requirement where
  | nationality | dualCrime | finality | consent | states
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "1"
       "向外国移管被判刑人应当符合下列条件"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "1.1"
         "被判刑人是该国国民", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "1.2"
         "对被判刑人判处刑罚所针对的行为根据该国法律也构成犯罪", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "1.3"
         "对被判刑人判处刑罚的判决已经发生法律效力", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "1.4"
         "被判刑人书面同意移管，或者因被判刑人年龄、身体、精神等状况确有必要，经其代理人书面同意移管", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "1.5"
         "中华人民共和国和该国均同意移管", .relatedProvision, "第5项。"⟩]
     conclusion := "五项均须具备，个人同意和两国同意分开核。"
     scopeNote := "向外国移管。" },
   [.nationality, .dualCrime, .finality, .consent, .states]⟩

@[legal_model] def requirementsTerms : LegalModel.EnumerationMapping requirements where
  entries := [
    ("被判刑人是该国国民", [.nationality]),
    ("对被判刑人判处刑罚所针对的行为根据该国法律也构成犯罪", [.dualCrime]),
    ("对被判刑人判处刑罚的判决已经发生法律效力", [.finality]),
    ("被判刑人书面同意移管，或者因被判刑人年龄、身体、精神等状况确有必要", [.consent]),
    ("中华人民共和国和该国均同意移管", [.states])]


@[legal_model] structure Transfer where
  national : FactStatus
  crimeThere : FactStatus
  final : FactStatus
  written : FactStatus
  necessary : FactStatus
  proxyWritten : FactStatus
  chinaAgrees : FactStatus
  foreignAgrees : FactStatus

@[legal_model] def transferConditions : LegalModel (Transfer → FactStatus) :=
  ⟨{ source := requirements.reading.source
     methods := [.literal]
     conclusion := "本人书面同意可独立满足第四项，代理人书面同意须另有必要性。"
     scopeNote := "只判断第一款，不排除第二款事由。"
     externalFacts := ["国籍、双重犯罪、判决效力、书面意愿、因本人状况确有必要、两国同意。"] },
   fun f =>
     let check : Requirement → FactStatus
       | .nationality => f.national
       | .dualCrime => f.crimeThere
       | .finality => f.final
       | .consent => f.written.or (f.necessary.and f.proxyWritten)
       | .states => f.chinaAgrees.and f.foreignAgrees
     FactStatus.all (requirements.expected.map check)⟩

theorem transfer_iff (f : Transfer) :
    transferConditions.expected f = .established ↔
      f.national = .established ∧ f.crimeThere = .established ∧ f.final = .established ∧
      (f.written = .established ∨ (f.necessary = .established ∧ f.proxyWritten = .established)) ∧
      f.chinaAgrees = .established ∧ f.foreignAgrees = .established := by
  simp [transferConditions, requirements, FactStatus.all, FactStatus.and_eq_established_iff, either]

@[legal_model, legal_non_action] inductive TransferGround where
  | sentence | shortTerm | pending | other
  deriving DecidableEq

@[legal_model] def transferGrounds : LegalModel (List TransferGround) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "2"
       "有下列情形之一的，可以拒绝移管"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "2.1"
         "被判刑人被判处死刑缓期执行或者无期徒刑，但请求移管时已经减为有期徒刑的除外", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "2.2"
         "在请求移管时，被判刑人剩余刑期不足一年", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "2.3"
         "被判刑人在中华人民共和国境内存在尚未了结的诉讼", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "2.4"
         "其他不宜移管的情形", .relatedProvision, "第4项。"⟩]
     conclusion := "任一项可作为拒绝理由。"
     scopeNote := "仅向外国移管，按请求时核实。" },
   [.sentence, .shortTerm, .pending, .other]⟩

@[legal_model] def transferGroundsTerms : LegalModel.EnumerationMapping transferGrounds where
  entries := [
    ("被判刑人被判处死刑缓期执行或者无期徒刑，但请求移管时已经减为有期徒刑的除外", [.sentence]),
    ("在请求移管时，被判刑人剩余刑期不足一年", [.shortTerm]),
    ("被判刑人在中华人民共和国境内存在尚未了结的诉讼", [.pending]),
    ("其他不宜移管的情形", [.other])]

/-- 由刑期执行资料给出同一请求时点的剩余日数和满一个公历年对应的实际日数。
不自行选择刑期起算和折抵口径。none 为不能比较。 -/
@[legal_model] def shortTerm : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 56 "2.2"
       "在请求移管时，被判刑人剩余刑期不足一年"
     methods := [.literal]
     conclusion := "不足严格排除相等。"
     scopeNote := "仅比较已经核定的两个时长，不把一年换算为固定日数。"
     externalFacts := ["剩余刑期和同口径一年时长，缺证或口径不一致时传入空值。"] },
   fun term => match term with
     | some (left, year) =>
       -- time-period-approx-ok: 仅校验外部核定的公历年实际跨度，平闰均可，不以固定日数代替一年。
       if year = 365 ∨ year = 366 then FactStatus.ofBool (decide (left < year))
       else .undetermined
     | none => .undetermined⟩

theorem term_edges (y : Nat) (h : y = 365 ∨ y = 366) :
    shortTerm.expected (some (y - 1, y)) = .established ∧
    shortTerm.expected (some (y, y)) = .negated ∧
    shortTerm.expected (some (y + 1, y)) = .negated := by
  rcases h with rfl | rfl <;> decide

theorem term_unknown (d y : Nat) (h : ¬(y = 365 ∨ y = 366)) :
    shortTerm.expected (some (d, y)) = .undetermined ∧
    shortTerm.expected none = .undetermined := by simp [shortTerm, h]

@[legal_model] def transferRefusal :
    LegalModel (FactStatus → FactStatus → Option (Nat × Nat) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := transferGrounds.reading.source
     methods := [.literal]
     conclusion := "减为有期徒刑只排除第一项，不排除其他事由。"
     scopeNote := "死缓或无期尚未减为有期却填有期余刑，资料矛盾时待核。只核裁量依据。"
     externalFacts := ["原判死缓或无期、请求时已减为有期、刑期资料、境内未结诉讼及其他不宜情形。"] },
   fun severe reduced term pending other =>
     let check : TransferGround → FactStatus
       | .sentence => severe.and reduced.not
       | .shortTerm => shortTerm.expected term
       | .pending => pending
       | .other => other
     match severe, reduced, term with
     | .established, .negated, some _ => .undetermined
     | _, _, _ => (transferGrounds.expected.map check).foldr FactStatus.or .negated⟩

theorem commutation (t : Option (Nat × Nat)) (p o : FactStatus) :
    transferRefusal.expected .established .negated none p o = .established ∧
    (∀ d, transferRefusal.expected .established .negated (some d) p o = .undetermined) ∧
    (transferRefusal.expected .established .established t p o = .established ↔
      shortTerm.expected t = .established ∨ p = .established ∨ o = .established) := by
  simp [transferRefusal, transferGrounds, FactStatus.not, FactStatus.and, either]

-- 核查主条号及各项、转引条款的归属。条号错引不会自行改变计算结果。
example :
    let articles := fun (r : Interpretation.Reading LawSource.SourceText) =>
      r.source.provision.article :: r.supporting.map (fun s => s.source.provision.article)
    [articles prohibited.reading,
     articles parties.reading,
     articles domesticBar.reading,
     articles details.reading,
     articles filing.reading,
     articles language.reading,
     articles grounds.reading,
     articles intake.reading,
     articles returnWithReasons.reading,
     articles conditionalDecision.reading,
     articles renewal.reading,
     articles restitution.reading,
     articles sharing.reading,
     articles requirements.reading,
     articles transferGrounds.reading,
     articles shortTerm.reading] =
    [[4], [4], [4], [13,13,13,13,13,13,13,13], [13,13], [13,3],
     [14,14,14,14,14,14,14,14], [15,15], [16,16,4,14], [16,16],
     [44,44], [53], [54], [56,56,56,56,56,56], [56,56,56,56,56], [56]] := by rfl

end CnLaw.Semantics.InternationalCriminalAssistance.IncomingRequests

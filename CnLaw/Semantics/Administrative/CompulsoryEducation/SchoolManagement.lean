import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国义务教育法》学校管理、教科书与收费
2018-12-29 第二次修正并施行。全国人大常委会公报 2019 年第 1 号
https://wb.flk.npc.gov.cn/flfg/PDF/d7b6432843a84794ad1d8007f529d708.pdf

第22、53条区分行政机关分校与学校分班。第25、38、56条追踪不同主体的责任。
第39、44条分别查审定和资助。每次只核本法适用的同一事项，事实冲突归入未定。
否定只针对所问条件。主体不符或未明时不判断该主体责任。
-/

namespace CnLaw.Semantics.CompulsoryEducation.SchoolManagement
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 仅在核实适用主体后才对该主体返回结论。 -/
@[legal_auxiliary "共用的三值运算，首项未获确证时屏蔽第二项"]
private def scopedResult (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 分别核对机关划分学校、学校分设班级。两项可由不同主体同时实施。 -/
@[legal_model] def grouping :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 22, "1"⟩,
       "县级以上人民政府及其教育行政部门应当促进学校均衡发展，缩小学校之间办学条件的差距，不得将学校分为重点学校和非重点学校。学校不得分设重点班和非重点班。"⟩
     methods := [.literal]
     conclusion := "前一禁令约束县级以上政府及其教育行政部门，后一禁令约束学校。"
     scopeNote := "只核两项禁令，不以学校间条件差距推定已划分重点。"
     externalFacts := ["机关资格、是否划分重点与非重点学校、学校资格、是否分设重点与非重点班。"] },
   fun authority ranked school tracked =>
     (scopedResult authority ranked, scopedResult school tracked)⟩

theorem classes_without_school_ranking (t : FactStatus) :
    grouping.expected .established .negated .established t = (.negated, t) ∧
    grouping.expected .established .established .established t = (.established, t) := by
  constructor <;> rfl

theorem wrong_level (a r s t : FactStatus) (h : a ≠ .established) :
    (grouping.expected a r s t).1 = .undetermined := by
  simp [grouping, scopedResult, h]

/-- 对同一机关核对学校性质改变。公办属性取行为前状态。 -/
@[legal_model] def conversion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 22, "2"⟩,
       "县级以上人民政府及其教育行政部门不得以任何名义改变或者变相改变公办学校的性质。"⟩
     methods := [.literal]
     conclusion := "任何名义下的直接或变相改变都受约束，须涉及公办学校。"
     scopeNote := "不按名称推断是否发生性质改变。"
     externalFacts := ["机关资格、原属公办、直接改变、变相改变。"] },
   fun authority publicBefore direct disguised =>
     scopedResult authority (publicBefore.and (direct.or disguised))⟩

theorem conversion_iff (a p d v : FactStatus) :
    conversion.expected a p d v = .established ↔
      a = .established ∧ p = .established ∧ (d = .established ∨ v = .established) := by
  cases a <;> simp [conversion, scopedResult, FactStatus.and_eq_established_iff, either]

/-- 同一机关的两类行为。严重程度和所查个人的直接责任均针对本次已查行为。 -/
@[legal_model] structure Administration where
  competentLevel : FactStatus
  rankedSchools : FactStatus
  publicBefore : FactStatus
  directChange : FactStatus
  disguisedChange : FactStatus
  serious : FactStatus
  responsible : FactStatus

/-- 第一项为上级政府或其教育行政部门责令限期改正并通报批评，第二项为个人行政处分。 -/
@[legal_model] def administrativeResponse :
    LegalModel (Administration → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 53, "1"⟩,
       "县级以上人民政府或者其教育行政部门有下列情形之一的，由上级人民政府或者其教育行政部门责令限期改正、通报批评；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 53, "1.1"⟩,
         "将学校分为重点学校和非重点学校的；"⟩, .relatedProvision, "划分学校。"⟩,
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 53, "1.2"⟩,
         "改变或者变相改变公办学校性质的。"⟩, .relatedProvision, "改变性质。"⟩,
       ⟨grouping.reading.source, .relatedProvision, "仅取机关行为。"⟩,
       ⟨conversion.reading.source, .relatedProvision, "公办学校性质保护。"⟩]
     conclusion := "任一项即须限期改正并通报批评，个人行政处分另须情节严重且负直接责任。"
     scopeNote := "仅第1款。分班另查第57条，不确定具体处分种类。"
     externalFacts := ["县级以上政府或其教育行政部门资格、划分学校及改变性质事实、严重性、是否为直接负责的主管人员或其他直接责任人员。"] },
   fun f =>
     let ranked := (grouping.expected f.competentLevel f.rankedSchools
       .undetermined .undetermined).1
     let breach := ranked.or (conversion.expected f.competentLevel f.publicBefore
       f.directChange f.disguisedChange)
     (breach, scopedResult f.competentLevel ((breach.and f.serious).and f.responsible))⟩

theorem personal_discipline_iff (f : Administration) :
    (administrativeResponse.expected f).2 = .established ↔
      f.competentLevel = .established ∧
      (f.rankedSchools = .established ∨ (f.publicBefore = .established ∧
        (f.directChange = .established ∨ f.disguisedChange = .established))) ∧
      f.serious = .established ∧ f.responsible = .established := by
  cases h : f.competentLevel <;>
    simp [administrativeResponse, grouping, h, scopedResult, FactStatus.and_eq_established_iff,
      either, conversion_iff, and_assoc]

theorem ranking_alone (p d v r : FactStatus) :
    administrativeResponse.expected ⟨.established, .established, p, d, v, .negated, r⟩ =
      (.established, .negated) := rfl

theorem authority_unverified (f : Administration) (h : f.competentLevel ≠ .established) :
    administrativeResponse.expected f = (.undetermined, .undetermined) := by
  simp [administrativeResponse, grouping, conversion, scopedResult, h, FactStatus.or]

/-- 同一学校。收费与推销可并存。其他方式须独立核实属于第25条“等方式”。 -/
@[legal_model] structure SchoolConduct where
  school : FactStatus
  charged : FactStatus
  contraryToNationalRules : FactStatus
  promotionToStudents : FactStatus
  disguisedPromotionToStudents : FactStatus
  otherCoveredMeans : FactStatus
  seeksBenefitByMeans : FactStatus

/-- 分别返回违规收费和以所列或同类方式谋利。 -/
@[legal_model] def schoolBreaches : LegalModel (SchoolConduct → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 25, "1"⟩,
       "学校不得违反国家规定收取费用，不得以向学生推销或者变相推销商品、服务等方式谋取利益。"⟩
     methods := [.literal]
     conclusion := "收费须违反国家规定。向学生直接或变相推销商品、服务等方式须与谋利相联。"
     scopeNote := "不自行认定收费依据或其他方式是否同类，不要求已查明违法所得。"
     externalFacts := ["学校身份、收取事实及该收费项目与国家规定的抵触、向学生推销或变相推销商品或服务、其他涵盖方式、借此谋利。"] },
   fun f =>
     let means := (f.promotionToStudents.or f.disguisedPromotionToStudents).or f.otherCoveredMeans
     (scopedResult f.school (f.charged.and f.contraryToNationalRules),
      scopedResult f.school (means.and f.seeksBenefitByMeans))⟩

theorem promotion_iff (f : SchoolConduct) :
    (schoolBreaches.expected f).2 = .established ↔
      f.school = .established ∧
      ((f.promotionToStudents = .established ∨ f.disguisedPromotionToStudents = .established) ∨
        f.otherCoveredMeans = .established) ∧ f.seeksBenefitByMeans = .established := by
  cases h : f.school <;> simp [schoolBreaches, h, scopedResult, FactStatus.and_eq_established_iff, either]

theorem fee_rule_pending (f : SchoolConduct) (s : f.school = .established)
    (c : f.charged = .established) (u : f.contraryToNationalRules = .undetermined) :
    (schoolBreaches.expected f).1 = .undetermined := by
  simp [schoolBreaches, s, c, u, scopedResult, FactStatus.and]

/-- 同一人的两种身份及两种参与方式。第一项只判断行为，第二项核主体后的禁令违反。 -/
@[legal_model] def authorship :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 38, "2"⟩,
       "国家机关工作人员和教科书审查人员，不得参与或者变相参与教科书的编写工作。"⟩
     methods := [.literal]
     conclusion := "两类人员各自受禁，直接与变相参与任一即可。"
     scopeNote := "两类身份均未获确证时只报告参与事实，其他人员的责任待核。"
     externalFacts := ["国家机关工作人员身份、教科书审查人员身份、直接参与编写、变相参与编写。"] },
   fun official reviewer direct disguised =>
     let act := direct.or disguised
     (act, scopedResult (official.or reviewer) act)⟩

theorem authorship_iff (o r d v : FactStatus) :
    (authorship.expected o r d v).2 = .established ↔
      (o = .established ∨ r = .established) ∧ (d = .established ∨ v = .established) := by
  simp only [authorship, scopedResult]
  split <;> simp_all [either]

/-- 同一本教科书在各行为发生时分别核实审定状态，允许出版后、选用前完成审定。 -/
@[legal_model] def textbookUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 39, "2"⟩,
       "未经审定的教科书，不得出版、选用。"⟩
     methods := [.literal]
     conclusion := "出版和选用分别受禁，各以行为时是否已经审定为准。"
     scopeNote := "不要求先出版才可能违法选用，不推断审定效力的起止。"
     externalFacts := ["是否出版、出版时已审定、是否选用、选用时已审定。"] },
   fun published atPublication selected atSelection =>
     (published.and atPublication.not, selected.and atSelection.not)⟩

theorem intervening_review (s : FactStatus) :
    textbookUse.expected .established .negated s .established =
      (.established, .negated) := by cases s <;> rfl

theorem selection_independent (p a : FactStatus) :
    (textbookUse.expected p a .established .negated).2 = .established ∧
    (textbookUse.expected p a .established .undetermined).2 = .undetermined := by
  constructor <;> rfl

/-- 各级政府对同一学生的免费供书和寄宿生活费补助义务。 -/
@[legal_model] def assistance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 44, "2"⟩,
       "各级人民政府对家庭经济困难的适龄儿童、少年免费提供教科书并补助寄宿生生活费。"⟩
     methods := [.literal]
     conclusion := "本款两项保障共用适龄和家庭经济困难条件，生活费补助另查寄宿。"
     scopeNote := "只查本款明示保障，不据此排除其他政策覆盖的学生。"
     externalFacts := ["适龄、家庭经济困难、寄宿状态。"] },
   fun age hardship boarding =>
     let eligible := age.and hardship
     (eligible, eligible.and boarding)⟩

theorem living_support_iff (a h b : FactStatus) :
    (assistance.expected a h b).2 = .established ↔
      (a = .established ∧ h = .established) ∧ b = .established := by
  simp only [assistance, FactStatus.and_eq_established_iff]

theorem books_independent (b : FactStatus) :
    assistance.expected .established .established b = (.established, b) := by cases b <;> rfl

/-- 责令退费与特定人员处分。责任针对本次收费，另行核实。 -/
@[legal_model] def refund :
    LegalModel (SchoolConduct → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 56, "1"⟩,
       "学校违反国家规定收取费用的，由县级人民政府教育行政部门责令退还所收费用；对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨schoolBreaches.reading.source, .relatedProvision, "取收费禁令。"⟩]
     conclusion := "县级政府教育行政部门责令退还违规收费，处分个人另查直接责任。"
     scopeNote := "不推定退款已完成，不查其他收费救济。"
     externalFacts := ["第25条收费事实、所查人是否为本次收费直接负责的主管人员或其他直接责任人员。"] },
   fun f responsible =>
     let fee := (schoolBreaches.expected f).1
     (fee, scopedResult f.school (fee.and responsible))⟩

theorem refund_iff (f : SchoolConduct) (r : FactStatus) :
    (refund.expected f r).1 = .established ↔
      f.school = .established ∧ f.charged = .established ∧
      f.contraryToNationalRules = .established := by
  cases h : f.school <;> simp [refund, schoolBreaches, scopedResult, h, FactStatus.and_eq_established_iff]

theorem refund_without_personal_finding (f : SchoolConduct) (s : f.school = .established)
    (c : f.charged = .established) (v : f.contraryToNationalRules = .established) :
    refund.expected f .undetermined = (.established, .undetermined) := by
  simp [refund, schoolBreaches, scopedResult, s, c, v, FactStatus.and]

/-- 未证实主体或同时否定行为要件、肯定该违法行为所得时，相关处置均待核。 -/
@[legal_auxiliary "两条三值证据冲突时屏蔽派生结果，供两组输出共用"]
private def consistentResult (scope breach proceeds result : FactStatus) : FactStatus :=
  scopedResult scope (if breach = .negated ∧ proceeds = .established then .undetermined else result)

/-- 依次为通报批评、没收违法所得和对所查直接责任人员的处分。 -/
@[legal_model] def promotionResponse :
    LegalModel (SchoolConduct → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 56, "2"⟩,
       "学校以向学生推销或者变相推销商品、服务等方式谋取利益的，由县级人民政府教育行政部门给予通报批评；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨schoolBreaches.reading.source, .relatedProvision, "取谋利禁令。"⟩]
     conclusion := "县级政府教育行政部门通报批评不以有违法所得为前提。没收另查所得，个人处分另查责任。"
     scopeNote := "只核同一谋利行为，不把违规收费金额当作违法所得。"
     assumptions := ["确认本次违法所得却否定对应违法行为时，处置待核。"]
     externalFacts := ["第25条推销等方式谋利事实、该行为的违法所得有无、是否为直接负责的主管人员或其他直接责任人员。"] },
   fun f proceeds responsible =>
     let breach := (schoolBreaches.expected f).2
     let check := consistentResult f.school breach proceeds
     (check breach, check (breach.and proceeds), check (breach.and responsible))⟩

theorem promotion_consequences (f : SchoolConduct) (g r : FactStatus)
    (h : (schoolBreaches.expected f).2 = .established) :
    promotionResponse.expected f g r = (.established, g, r) := by
  have s := ((promotion_iff f).mp h).1
  simp only [promotionResponse, h, s, consistentResult, scopedResult]
  cases g <;> cases r <;> rfl

theorem conflicting_proceeds (f : SchoolConduct) (r : FactStatus)
    (h : (schoolBreaches.expected f).2 = .negated) :
    promotionResponse.expected f .established r =
      (.undetermined, .undetermined, .undetermined) := by
  simp [promotionResponse, h, consistentResult, scopedResult]

theorem outside_school (f : SchoolConduct) (g r : FactStatus) (h : f.school ≠ .established) :
    refund.expected f r = (.undetermined, .undetermined) ∧
    promotionResponse.expected f g r = (.undetermined, .undetermined, .undetermined) := by
  simp [refund, promotionResponse, consistentResult, schoolBreaches, scopedResult, h]

/-- 依次为限期改正及行政处分、没收违法所得。 -/
@[legal_model] def authorResponse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 56, "3"⟩,
       "国家机关工作人员和教科书审查人员参与或者变相参与教科书编写的，由县级以上人民政府或者其教育行政部门根据职责权限责令限期改正，依法给予行政处分；有违法所得的，没收违法所得。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨authorship.reading.source, .relatedProvision, "编写主体和方式。"⟩]
     conclusion := "违规参与即触发县级以上政府或其教育行政部门依职责权限责令限期改正、依法给予行政处分。有违法所得才没收。"
     scopeNote := "只核处置条件，不指定具体有权机关或改正天数。"
     assumptions := ["确认本次违法所得却否定参与时，处置待核。"]
     externalFacts := ["第38条两类身份、两种参与事实、该行为有无违法所得。"] },
   fun o r d v proceeds =>
     let breach := (authorship.expected o r d v).2
     let check := consistentResult (o.or r) breach proceeds
     (check breach, check (breach.and proceeds))⟩

theorem reviewer_indirect (o d g : FactStatus) :
    authorResponse.expected o .established d .established g = (.established, g) := by
  cases o <;> cases d <;> cases g <;> rfl

theorem writer_outside_scope (o r d v g : FactStatus) (h : o.or r ≠ .established) :
    authorResponse.expected o r d v g = (.undetermined, .undetermined) := by
  simp [authorResponse, consistentResult, scopedResult, h]

-- 违规收费与借变相推销谋利可并存。仅后者查明无所得，前者仍须退费。
example :
    let f : SchoolConduct := ⟨.established, .established, .established, .negated,
      .established, .negated, .established⟩
    refund.expected f .negated = (.established, .negated) ∧
    promotionResponse.expected f .negated .established =
      (.established, .negated, .established) := by decide

example : authorResponse.expected .established .negated .negated .negated .established =
    (.undetermined, .undetermined) := by decide

-- 分班事实待定时不能从分校反推。学校主体不符也不能据此排除分班问题。
example : grouping.expected .established .established .negated .established =
    (.established, .undetermined) := rfl

-- 对照审查表，防止混用第53条两项与第56条三款，或把行为禁令误指向责任条款。
example :
    let sources := [grouping.reading.source, conversion.reading.source,
      schoolBreaches.reading.source, authorship.reading.source, textbookUse.reading.source,
      assistance.reading.source, administrativeResponse.reading.source,
      refund.reading.source, promotionResponse.reading.source, authorResponse.reading.source]
    let related := administrativeResponse.reading.supporting.map (·.source)
    (sources ++ related).map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(22, "1"), (22, "2"), (25, "1"), (38, "2"), (39, "2"), (44, "2"), (53, "1"),
       (56, "1"), (56, "2"), (56, "3"), (53, "1.1"), (53, "1.2"), (22, "1"), (22, "2")] := rfl

end CnLaw.Semantics.CompulsoryEducation.SchoolManagement

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitutional.PublicOffice.SanctionChoices

/-!
# 《中华人民共和国公务员法》录用、考核与处分
2018-12-29 修订，2019-06-01 施行。
https://wb.flk.npc.gov.cn/flfg/PDF/a4eda488197f43099e611ccef594f0bd.pdf

第25、26条分开审查报考资格与录用禁止。第34条核试用期，第38、39条核定期考核。
第62至65条核单项处分的程序、期间和解除。末尾用同一事实比较两部法律的解除条件。
每次只核一人一次程序。起算日计入，观察时点取当日开始，顺延和合并执行须另核。
-/

namespace CnLaw.Semantics.CivilServant.Discipline
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "只在适用范围已确认时输出三值判断"]
private def inScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_model] def qualification : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 25 "1"
       "报考公务员，除应当具备本法第十三条规定的条件以外，还应当具备省级以上公务员主管部门规定的拟任职位所要求的资格条件。"
     methods := [.literal]
     conclusion := "还应当表示一般条件和职位条件须同时满足。"
     scopeNote := "只核报考者的两组条件，不判断录用。"
     externalFacts := ["第十三条条件整体是否满足、相应主管部门规定的职位资格是否满足。"] },
   fun general post => general.and post⟩

theorem civil_post_qualifications (g p : FactStatus) :
    (qualification.expected g p = .established ↔ g = .established ∧ p = .established) ∧
    (qualification.expected g p = .negated ↔ g = .negated ∨ p = .negated) := by
  cases g <;> cases p <;> decide

@[legal_model, legal_non_action] inductive Bar where
  | criminalPenalty | partyExpulsion | publicExpulsion | jointSanction | otherLaw
  deriving DecidableEq

@[legal_model] def bars : LegalModel (List Bar) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 26 "1" "下列人员不得录用为公务员："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_045", "2019-06-01"⟩ 26 "1.1" "（一）因犯罪受过刑事处罚的；", .relatedProvision, "刑事处罚。"⟩,
       ⟨.inEdition ⟨"cn_04_045", "2019-06-01"⟩ 26 "1.2" "（二）被开除中国共产党党籍的；", .relatedProvision, "开除党籍。"⟩,
       ⟨.inEdition ⟨"cn_04_045", "2019-06-01"⟩ 26 "1.3" "（三）被开除公职的；", .relatedProvision, "开除公职。"⟩,
       ⟨.inEdition ⟨"cn_04_045", "2019-06-01"⟩ 26 "1.4" "（四）被依法列为失信联合惩戒对象的；", .relatedProvision, "依法列入。"⟩,
       ⟨.inEdition ⟨"cn_04_045", "2019-06-01"⟩ 26 "1.5" "（五）有法律规定不得录用为公务员的其他情形的。", .relatedProvision, "须有法律依据。"⟩]
     conclusion := "各项独立阻却录用，第五项保留其他法律规定的情形。"
     scopeNote := "不从一般失信记录推定依法列入。" },
   [.criminalPenalty, .partyExpulsion, .publicExpulsion, .jointSanction, .otherLaw]⟩

@[legal_model] def barTerms : LegalModel.EnumerationMapping bars :=
  { entries := [("因犯罪受过刑事处罚的", [.criminalPenalty]), ("被开除中国共产党党籍的", [.partyExpulsion]),
      ("被开除公职的", [.publicExpulsion]), ("被依法列为失信联合惩戒对象的", [.jointSanction]),
      ("有法律规定不得录用为公务员的其他情形的", [.otherLaw])] }

@[legal_model] def barred : LegalModel ((Bar → FactStatus) → FactStatus) :=
  ⟨{ source := bars.reading.source
     supporting := bars.reading.supporting
     methods := [.literal]
     conclusion := "有一项成立即禁止，全部排除才能否定本条禁止。"
     scopeNote := "只核拟录用人员，不推出应当录用。"
     externalFacts := ["逐项事实和第五项法律适用。"] },
   fun f => bars.expected.foldr (fun b acc => (f b).or acc) .negated⟩

theorem civil_recruitment_veto (f : Bar → FactStatus) :
    (barred.expected f = .established ↔ ∃ b, f b = .established) ∧
    (barred.expected f = .negated ↔ ∀ b, f b = .negated) := by
  have yes (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [barred, bars, List.foldr, yes, FactStatus.or_eq_negated_iff]
  constructor
  · constructor
    · rintro (h|h|h|h|h|h)
      · exact ⟨.criminalPenalty, h⟩
      · exact ⟨.partyExpulsion, h⟩
      · exact ⟨.publicExpulsion, h⟩
      · exact ⟨.jointSanction, h⟩
      · exact ⟨.otherLaw, h⟩
      · contradiction
    · rintro ⟨b,h⟩
      cases b <;> simp [h]
  · constructor
    · rintro ⟨a,b,c,d,e,_⟩ i
      cases i <;> assumption
    · exact fun h => ⟨h _,h _,h _,h _,h _,True.intro⟩

example : qualification.expected .established .established = .established ∧
    barred.expected (fun b => if b = .otherLaw then .undetermined else .negated) =
      .undetermined := by decide

/-- 公历月末日也算期内。无起日、非法日期、倒序或无期间时不返回时段。 -/
@[legal_auxiliary "给定月数，区分观察日是否已经越过含首日的末日"]
private def past (start : Option Ymd) (today : Ymd) (months : Option Nat) : Option Bool := do
  let s ← start
  let last ← s.addMonthsInclusive? (← months)
  if today.valid && s.le today then some (last.lt today) else none

/-- 依次为应任职、应取消录用。 -/
@[legal_model] def probation : LegalModel
    (FactStatus → Option Ymd → Ymd → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 34 "1"
       "新录用的公务员试用期为一年。试用期满合格的，予以任职；不合格的，取消录用。"
     methods := [.literal]
     conclusion := "满一年后依期满合格与否分流。期内两项期满后果均未触发。"
     scopeNote := "须核明新录用且正常计期。顺延或提前取消等情形另核。"
     assumptions := ["一年按含首日的十二个公历月，目标月缺日取月末。"]
     externalFacts := ["适用普通试用期、报到日、观察日、期满考核是否合格。"] },
   fun ordinary start today passed =>
     if ordinary = .established then
       match past start today (some 12) with
       | some true => (passed, passed.not)
       | some false => (.negated, .negated)
       | none => (.undetermined, .undetermined)
     else (.undetermined, .undetermined)⟩

theorem civil_probation_cutoff (s d last : Ymd) (p : FactStatus)
    (h : s.addMonthsInclusive? 12 = some last) (v : d.valid = true) (o : s.le d = true) :
    probation.expected .established (some s) d p =
      if last.lt d then (p, p.not) else (.negated, .negated) := by
  cases k : last.lt d <;> simp [probation, past, h, v, o, k]

theorem civil_probation_incomplete (s d : Ymd) (p a : FactStatus) :
    probation.expected a none d p = (.undetermined, .undetermined) ∧
    (s.valid = false ∨ d.valid = false ∨ s.le d = false ∨ a ≠ .established →
      probation.expected a (some s) d p = (.undetermined, .undetermined)) := by
  constructor
  · cases a <;> rfl
  · rintro (h|h|h|h)
    · simp [probation, past, Ymd.addMonthsInclusive?, h]
    · simp [probation, past, h]
    · cases k : s.addMonthsInclusive? 12 <;> simp [probation, past, k, h]
    · simp [probation, h]

example : probation.expected .established (some ⟨2024,2,29⟩) ⟨2025,3,1⟩ .negated =
    (.negated, .established) := by decide

@[legal_model, legal_non_action] inductive Rating where
  | excellent | competent | basic | incompetent
  deriving DecidableEq

@[legal_model] def ratings : LegalModel (List Rating) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 38 "1"
       "定期考核的结果分为优秀、称职、基本称职和不称职四个等次。"
     methods := [.literal]
     conclusion := "基本称职独立于称职和不称职。"
     scopeNote := "仅定期考核，未定等次另用空值。" },
   [.excellent, .competent, .basic, .incompetent]⟩

@[legal_model] def ratingTerms : LegalModel.EnumerationMapping ratings :=
  { entries := [("优秀", [.excellent]), ("称职", [.competent]),
      ("基本称职", [.basic]), ("不称职", [.incompetent])] }

@[legal_model] def ratingNotice : LegalModel
    (Option Rating → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 38 "2"
       "定期考核的结果应当以书面形式通知公务员本人。"
     methods := [.literal, .systematic]
     supporting := [⟨ratings.reading.source, .relatedProvision, "通知对象是四等次中的结果。"⟩]
     conclusion := "须同时具备书面形式和本人受通知。"
     scopeNote := "仅核已确定结果的通知，不据通知瑕疵推定结果无效。"
     externalFacts := ["公务员定期考核等次、书面形式、是否通知本人。"] },
   fun result written personal =>
     match result with
     | some r => inScope (.ofBool (ratings.expected.contains r)) (written.and personal)
     | none => .undetermined⟩

theorem civil_rating_notice (r : Rating) (w p : FactStatus) :
    (ratingNotice.expected (some r) w p = .established ↔ w = .established ∧ p = .established) ∧
    ratingNotice.expected none w p = .undetermined := by
  cases r <;> exact ⟨FactStatus.and_eq_established_iff w p, rfl⟩

/-- 考核结果的用途类别，不表示机关已经采取相应措施。 -/
@[legal_model, legal_non_action] inductive Use where
  | position | office | rank | level | salary | reward | training | dismissal
  deriving DecidableEq

@[legal_model] def uses : LegalModel (List Use) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 39 "1"
       "定期考核的结果作为调整公务员职位、职务、职级、级别、工资以及公务员奖励、培训、辞退的依据。"
     methods := [.literal]
     conclusion := "前五项对应调整对象，后三项对应人事事项。"
     scopeNote := "列为依据不决定处理结果。" },
   [.position, .office, .rank, .level, .salary, .reward, .training, .dismissal]⟩

@[legal_model] def useTerms : LegalModel.EnumerationMapping uses :=
  { entries := [("职位", [.position]), ("职务", [.office]), ("职级", [.rank]), ("级别", [.level]),
      ("工资", [.salary]), ("奖励", [.reward]), ("培训", [.training]), ("辞退", [.dismissal])] }

@[legal_model] def assessment : LegalModel
    (Option Rating → FactStatus → FactStatus → FactStatus × Option (Rating × List Use)) :=
  ⟨{ source := uses.reading.source
     methods := [.systematic]
     supporting := [⟨ratings.reading.source, .relatedProvision, "等次。"⟩,
       ⟨ratingNotice.reading.source, .relatedProvision, "另核通知。"⟩]
     conclusion := "各等次均列出法定用途，另报通知合规性。"
     scopeNote := "同一次定期考核，不判断个案可否辞退。"
     externalFacts := ["等次及通知情况。"] },
   fun result w p => (ratingNotice.expected result w p, result.map fun r => (r, uses.expected))⟩

theorem civil_rating_uses (r : Rating) (w p : FactStatus) :
    assessment.expected (some r) w p = (w.and p, some (r,
      [.position, .office, .rank, .level, .salary, .reward, .training, .dismissal])) ∧
    assessment.expected none w p = (.undetermined, none) := by
  cases r <;> exact ⟨rfl,rfl⟩

@[legal_model, legal_non_action] inductive Penalty where
  | warning | demerit | major | downgrade | removal | expulsion
  deriving DecidableEq

@[legal_model] def penalties : LegalModel (List Penalty) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 62 "1"
       "处分分为：警告、记过、记大过、降级、撤职、开除。"
     methods := [.literal]
     conclusion := "开除也是处分，须与有固定期间的五类区分。"
     scopeNote := "只分类，不选定个案处分。" },
   [.warning, .demerit, .major, .downgrade, .removal, .expulsion]⟩

@[legal_model] def penaltyTerms : LegalModel.EnumerationMapping penalties :=
  { entries := [("警告", [.warning]), ("记过", [.demerit]), ("记大过", [.major]),
      ("降级", [.downgrade]), ("撤职", [.removal]), ("开除", [.expulsion])] }

/-- 只查已经作出的处分。加重须核明系因申辩所致。 -/
@[legal_model] structure Record where
  investigationOrdered : FactStatus
  findingsDisclosed : FactStatus
  basisDisclosed : FactStatus
  hearingRespected : FactStatus
  aggravatedForDefence : FactStatus
  timely : FactStatus
  competent : FactStatus
  prescribedProcedure : FactStatus
  writtenToPerson : FactStatus

@[legal_model] def procedure : LegalModel (FactStatus → Record → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 63 "2"
       "公务员违纪违法的，应当由处分决定机关决定对公务员违纪违法的情况进行调查，并将调查认定的事实以及拟给予处分的依据告知公务员本人。公务员有权进行陈述和申辩；处分决定机关不得因公务员申辩而加重处分。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_045", "2019-06-01"⟩ 63 "3"
       "处分决定机关认为对公务员应当给予处分的，应当在规定的期限内，按照管理权限和规定的程序作出处分决定。处分决定应当以书面形式通知公务员本人。",
       .relatedProvision, "决定与通知。"⟩]
     conclusion := "调查决定、两项告知、保障陈述申辩、不因申辩加重和决定通知要求均须满足。"
     scopeNote := "限违纪违法且机关认为应处分并已作决定的公务员。只核第二、三款。"
     externalFacts := ["适用范围及各程序事实，包括法定期限、权限和程序是否符合规定。"] },
   fun applies f => inScope applies (.all [f.investigationOrdered, f.findingsDisclosed,
     f.basisDisclosed, f.hearingRespected, f.aggravatedForDefence.not, f.timely,
     f.competent, f.prescribedProcedure, f.writtenToPerson])⟩

theorem civil_discipline_procedure (f : Record) :
    procedure.expected .established f = .established ↔
      f.investigationOrdered = .established ∧ f.findingsDisclosed = .established ∧
      f.basisDisclosed = .established ∧ f.hearingRespected = .established ∧
      f.aggravatedForDefence = .negated ∧ f.timely = .established ∧
      f.competent = .established ∧ f.prescribedProcedure = .established ∧
      f.writtenToPerson = .established := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [procedure, inScope, FactStatus.all_eq_established_iff, neg]

example (f : Record) : procedure.expected .negated f = .undetermined := rfl

@[legal_model] def payBars : LegalModel (List Penalty) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 64 "1"
       "其中受记过、记大过、降级、撤职处分的，不得晋升工资档次。"
     methods := [.literal]
     conclusion := "其中限定工资档次禁令的处分范围。"
     scopeNote := "只核受处分期间。" },
   [.demerit, .major, .downgrade, .removal]⟩

@[legal_model] def payTerms : LegalModel.EnumerationMapping payBars :=
  { entries := [("记过", [.demerit]), ("记大过", [.major]), ("降级", [.downgrade]), ("撤职", [.removal])] }

@[legal_model] def terms : LegalModel (List (Penalty × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 64 "2"
       "受处分的期间为：警告，六个月；记过，十二个月；记大过，十八个月；降级、撤职，二十四个月。"
     methods := [.literal]
     conclusion := "降级与撤职同为二十四个月。开除未列。"
     scopeNote := "单项处分，单位为公历月。" },
   [(.warning, 6), (.demerit, 12), (.major, 18), (.downgrade, 24), (.removal, 24)]⟩

@[legal_model] def termWords : LegalModel.EnumerationMapping terms :=
  { entries := [("警告，六个月", [(.warning, 6)]), ("记过，十二个月", [(.demerit, 12)]),
      ("记大过，十八个月", [(.major, 18)]), ("降级、撤职，二十四个月", [(.downgrade, 24), (.removal, 24)])] }

theorem civil_penalty_catalogue (p : Penalty) :
    p ∈ penalties.expected ∧ terms.expected.lookup p =
      match p with
      | .warning => some 6
      | .demerit => some 12
      | .major => some 18
      | .downgrade | .removal => some 24
      | .expulsion => none := by
  cases p <;> decide

/-- 已过末日、职务职级级别禁升、工资档次禁升。期外不推定解除。 -/
@[legal_model] structure Window where
  elapsed : FactStatus
  careerBar : FactStatus
  payBar : FactStatus
  deriving DecidableEq

@[legal_model] def window : LegalModel (FactStatus → Penalty → Option Ymd → Ymd → Window) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 64 "1"
       "公务员在受处分期间不得晋升职务、职级和级别，"
     methods := [.literal, .systematic]
     supporting := [⟨payBars.reading.source, .relatedProvision, "工资档次另列。"⟩,
       ⟨terms.reading.source, .relatedProvision, "各项期间。"⟩,
       ⟨penalties.reading.source, .relatedProvision, "种类。"⟩]
     conclusion := "在期内，职务、职级和级别一并禁升。工资档次只查其中四类。"
     scopeNote := "仅判断本款期内限制。期外不推定可以晋升。开除无定期，三项未决。"
     assumptions := ["含起算日，按公历月计至对应日前一日，无相应日时依内核含首日算法截至月末。"]
     externalFacts := ["适用本条的单项处分、种类、核定起日及观察日。"] },
   fun applies p start today =>
     if applies = .established then
       match past start today (terms.expected.lookup p) with
       | some true => ⟨.established, .negated, .negated⟩
       | some false => ⟨.negated, .established, .ofBool (payBars.expected.contains p)⟩
       | none => ⟨.undetermined, .undetermined, .undetermined⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem civil_discipline_cutoff (p : Penalty) (s d last : Ymd) (n : Nat)
    (t : terms.expected.lookup p = some n) (h : s.addMonthsInclusive? n = some last)
    (v : d.valid = true) (o : s.le d = true) :
    window.expected .established p (some s) d =
      if last.lt d then ⟨.established, .negated, .negated⟩
      else ⟨.negated, .established, .ofBool (decide (p ≠ .warning))⟩ := by
  have pay : payBars.expected.contains p = decide (p ≠ .warning) := by
    cases p <;> first | decide | contradiction
  cases k : last.lt d <;> simp only [window, past, t, ite_true, pay] <;>
    simp [h, v, o, k]

theorem civil_discipline_no_clock (a : FactStatus) (p : Penalty) (s d : Ymd) :
    window.expected a p none d = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    (s.valid = false ∨ d.valid = false ∨ s.le d = false ∨ a ≠ .established ∨ p = .expulsion →
      window.expected a p (some s) d = ⟨.undetermined, .undetermined, .undetermined⟩) := by
  constructor
  · cases a <;> rfl
  · rintro (h|h|h|h|rfl)
    · cases k : terms.expected.lookup p <;> simp [window, past, k, Ymd.addMonthsInclusive?, h]
    · simp [window, past, h]
    · cases k : terms.expected.lookup p with
      | none => simp [window, past, k]
      | some n => cases l : s.addMonthsInclusive? n <;> simp [window, past, k, l, h]
    · simp [window, h]
    · cases a <;> rfl

@[legal_model] def nonRestoring : LegalModel (List Penalty) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 65 "2"
       "但是，解除降级、撤职处分的，不视为恢复原级别、原职务、原职级。"
     methods := [.literal]
     conclusion := "这两类解除不能视为恢复原状。"
     scopeNote := "不涉及撤销错误处分。" },
   [.downgrade, .removal]⟩

@[legal_model] def nonRestoringTerms : LegalModel.EnumerationMapping nonRestoring :=
  { entries := [("降级", [.downgrade]), ("撤职", [.removal])] }

/-- 按第65条第一款单独核自动解除条件。期满由期间模型提供。 -/
@[legal_model] def automatic : LegalModel
    (FactStatus → Penalty → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 65 "1"
       "公务员受开除以外的处分，在受处分期间有悔改表现，并且没有再发生违纪违法行为的，处分期满后自动解除。"
     methods := [.literal]
     conclusion := "开除排除在外。其余须期满、期内悔改且无再次违纪违法。"
     scopeNote := "只核本款条件。未满足不推出永久不得解除。"
     externalFacts := ["受处分公务员、种类、是否已过末日、期内悔改及再有违纪违法的事实。"] },
   fun applies p elapsed repent again =>
     inScope applies (if p = .expulsion then .negated else elapsed.and (repent.and again.not))⟩

theorem civil_automatic_release (p : Penalty) (e r a : FactStatus) :
    automatic.expected .established p e r a = .established ↔
      p ≠ .expulsion ∧ e = .established ∧ r = .established ∧ a = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  by_cases h : p = .expulsion <;> simp [automatic, inScope, h, FactStatus.and_eq_established_iff, neg]

/-- 解除后晋升不再受原处分影响、适用不视为恢复原状条款。 -/
@[legal_model] def afterRelease : LegalModel (Penalty → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_045", "2019-06-01"⟩ 65 "2"
       "解除处分后，晋升工资档次、级别和职务、职级不再受原处分的影响。"
     methods := [.literal, .systematic]
     supporting := [⟨nonRestoring.reading.source, .relatedProvision, "不视为恢复的两类。"⟩,
       ⟨automatic.reading.source, .relatedProvision, "开除不适用。"⟩]
     conclusion := "解除后排除原处分对晋升的影响，另核是否明文不视为恢复。"
     scopeNote := "未确认解除或输入开除时不判解除后效果。不判晋升资格。"
     externalFacts := ["公务员处分种类和解除事实。"] },
   fun p released =>
     if p ≠ .expulsion ∧ released = .established then
       (.established, .ofBool (nonRestoring.expected.contains p))
     else (.undetermined, .undetermined)⟩

theorem civil_release_effects (p : Penalty) (r : FactStatus) :
    afterRelease.expected p r =
      if r = .established ∧ p ≠ .expulsion then
        (.established, .ofBool (decide (p = .downgrade ∨ p = .removal)))
      else (.undetermined, .undetermined) := by
  cases p <;> cases r <;> decide

/-- 同一警告满六个月且有悔改。再次违纪但未再有应受政务处分的违法行为时，
两条文的自动解除条件不同。只比较文字门槛，适用关系待法学复核。 -/
theorem civil_repeat_threshold :
    Interpretation.DisagreeOn
      (fun f : FactStatus × FactStatus => f.1 ≠ .undetermined ∧ f.2 ≠ .undetermined)
      (fun f => automatic.expected .established .warning .established .established
        (f.1.or f.2) = .established)
      (fun f => (PublicOffice.SanctionChoices.effects.expected .warning .established 6
        .established f.2).released = .established) := by
  -- 第一项仅指其余违纪违法，第二项指应给予政务处分的违法行为。
  exact ⟨(.established, .negated), by decide, Or.inr ⟨rfl, by decide⟩⟩

/-- 期满前一日、末日和次日。相邻日按公历序数界定。 -/
theorem civil_term_neighbours (p : Penalty) (s d last : Ymd) (n : Nat)
    (t : terms.expected.lookup p = some n) (h : s.addMonthsInclusive? n = some last)
    (v : d.valid = true) (o : s.le d = true) :
    let w := window.expected .established p (some s) d
    ((d.toOrdinal + 1 = last.toOrdinal ∨ d = last) → w.careerBar = .established) ∧
    (d.toOrdinal = last.toOrdinal + 1 →
      automatic.expected .established p w.elapsed .established .negated = .established) := by
  dsimp only
  rw [civil_discipline_cutoff p s d last n t h v o]
  have order := toOrdinal_lt_iff (addMonthsInclusive?_valid h).2 v
  constructor
  · intro hd
    have k : ¬ last.lt d = true := by rw [← order]; rcases hd with hd|rfl <;> omega
    rw [ite_eq_right k]
  · intro hd
    rw [ite_eq_left (order.mp (by omega)), civil_automatic_release]
    exact ⟨by rintro rfl; contradiction, rfl, rfl, rfl⟩

theorem civil_probation_neighbours (s d last : Ymd) (p : FactStatus)
    (h : s.addMonthsInclusive? 12 = some last) (v : d.valid = true) (o : s.le d = true) :
    let result := probation.expected .established (some s) d p
    ((d.toOrdinal + 1 = last.toOrdinal ∨ d = last) → result = (.negated, .negated)) ∧
    (d.toOrdinal = last.toOrdinal + 1 → result = (p, p.not)) := by
  dsimp only
  rw [civil_probation_cutoff s d last p h v o]
  have order := toOrdinal_lt_iff (addMonthsInclusive?_valid h).2 v
  constructor
  · intro hd
    have k : ¬ last.lt d = true := by rw [← order]; rcases hd with hd|rfl <;> omega
    exact ite_eq_right k
  · intro hd
    exact ite_eq_left (order.mp (by omega))

example :
    window.expected .established .warning (some ⟨2023,8,31⟩) ⟨2024,2,29⟩ =
      ⟨.negated, .established, .negated⟩ ∧
    window.expected .established .warning (some ⟨2023,8,31⟩) ⟨2024,3,1⟩ =
      ⟨.established, .negated, .negated⟩ ∧
    window.expected .established .demerit (some ⟨2023,8,31⟩) ⟨2024,3,1⟩ =
      ⟨.negated, .established, .established⟩ := by decide

-- 锁定每个模型的主引和全部辅引，重复使用的法源也逐一核对。
example :
    let refs := [qualification.reading, bars.reading, barred.reading, probation.reading,
      ratings.reading, ratingNotice.reading, uses.reading, assessment.reading,
      penalties.reading, procedure.reading, payBars.reading, terms.reading, window.reading,
      nonRestoring.reading, automatic.reading, afterRelease.reading]
    (refs.flatMap fun r => r.source :: r.supporting.map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
      [(25,"1"), (26,"1"), (26,"1.1"), (26,"1.2"), (26,"1.3"), (26,"1.4"), (26,"1.5"),
       (26,"1"), (26,"1.1"), (26,"1.2"), (26,"1.3"), (26,"1.4"), (26,"1.5"),
       (34,"1"), (38,"1"), (38,"2"), (38,"1"), (39,"1"), (39,"1"), (38,"1"), (38,"2"),
       (62,"1"), (63,"2"), (63,"3"), (64,"1"), (64,"2"), (64,"1"), (64,"1"), (64,"2"),
       (62,"1"), (65,"2"), (65,"1"), (65,"2"), (65,"2"), (65,"1")] := rfl

end CnLaw.Semantics.CivilServant.Discipline

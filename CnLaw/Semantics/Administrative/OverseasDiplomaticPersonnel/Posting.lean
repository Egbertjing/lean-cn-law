import CnLaw.Semantics.Administrative.DiplomaticPersonnel.RankAuthority
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国驻外外交人员法》任用、派遣和离任
2009-10-31通过并公布，按全国目录以施行日2010-01-01标识版本。
https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/201802/t20180214_9276668.shtml

第6、7条查拟任人，第26条另查在任人员。第16、24条复用第11条职务类型，
第20条按实际衔级判断。第22、25条分别核验代理与任期调整。
事实指同一人同一阶段，证据冲突或不足的单项填未定。各项判断不代替实际人事决定。
-/

namespace CnLaw.Semantics.DiplomaticPersonnel.Posting
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "把三值析取的确证条件化为命题析取"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第6条拟任人的非年龄条件。 -/
@[legal_model, legal_non_action] inductive Qualification where
  | national
  | constitution
  | political | conduct
  | knowledge | ability | language
  | physical | mental | adaptation
  | other
  deriving DecidableEq

@[legal_model] def qualified1 : LegalModel (List Qualification) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 6, "1.1"⟩,
       "（一）具有中华人民共和国国籍；"⟩
     methods := [.literal]
     conclusion := "核实中国国籍。"
     scopeNote := "第6条拟任人的非年龄条件。" },
   [.national]⟩

@[legal_model] def qualified1Terms : LegalModel.EnumerationMapping qualified1 :=
  { entries := [("中华人民共和国国籍", [.national])] }

@[legal_model] def ageMet : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 6, "1.2"⟩,
       "（二）年满二十三周岁；"⟩
     methods := [.literal]
     conclusion := "年满包含本数，按已满周岁比较。"
     scopeNote := "不从出生日期推算周岁。"
     externalFacts := ["任用时的周岁数。"] },
   fun age => match age with
   | none => .undetermined
   | some years => .ofBool (decide (23 ≤ years))⟩

@[legal_model] def qualified3 : LegalModel (List Qualification) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 6, "1.3"⟩,
       "（三）拥护中华人民共和国宪法；"⟩
     methods := [.literal]
     conclusion := "须拥护宪法。"
     scopeNote := "第6条拟任人的非年龄条件。" },
   [.constitution]⟩

@[legal_model] def qualified3Terms : LegalModel.EnumerationMapping qualified3 :=
  { entries := [("拥护中华人民共和国宪法", [.constitution])] }

@[legal_model] def qualified4 : LegalModel (List Qualification) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 6, "1.4"⟩,
       "（四）具有良好的政治素质和品行；"⟩
     methods := [.literal]
     conclusion := "两项均须良好。"
     scopeNote := "第6条拟任人的非年龄条件。" },
   [.political, .conduct]⟩

@[legal_model] def qualified4Terms : LegalModel.EnumerationMapping qualified4 :=
  { entries := [("政治素质", [.political]), ("品行", [.conduct])] }

@[legal_model] def qualified5 : LegalModel (List Qualification) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 6, "1.5"⟩,
       "（五）具有胜任工作所需的专业知识、工作能力和语言能力；"⟩
     methods := [.literal]
     conclusion := "三项均以胜任工作为标准。"
     scopeNote := "第6条拟任人的非年龄条件。" },
   [.knowledge, .ability, .language]⟩

@[legal_model] def qualified5Terms : LegalModel.EnumerationMapping qualified5 :=
  { entries := [("专业知识", [.knowledge]), ("工作能力", [.ability]), ("语言能力", [.language])] }

@[legal_model] def qualified6 : LegalModel (List Qualification) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 6, "1.6"⟩,
       "（六）具有常驻国外所要求的身体条件、心理素质和适应能力；"⟩
     methods := [.literal]
     conclusion := "三项均须满足常驻国外要求。"
     scopeNote := "第6条拟任人的非年龄条件。" },
   [.physical, .mental, .adaptation]⟩

@[legal_model] def qualified6Terms : LegalModel.EnumerationMapping qualified6 :=
  { entries := [("身体条件", [.physical]), ("心理素质", [.mental]), ("适应能力", [.adaptation])] }

@[legal_model] def qualified7 : LegalModel (List Qualification) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 6, "1.7"⟩,
       "（七）法律规定的其他条件。"⟩
     methods := [.literal]
     conclusion := "其他法定条件须全部满足。"
     scopeNote := "第6条拟任人的非年龄条件。" },
   [.other]⟩

@[legal_model] def qualified7Terms : LegalModel.EnumerationMapping qualified7 :=
  { entries := [("法律规定的其他条件", [.other])] }

@[legal_model] def qualified : LegalModel (Option Nat → (Qualification → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 6, "1"⟩,
       "驻外外交人员应当具备下列条件："⟩
     methods := [.literal, .systematic]
     supporting := [⟨qualified1.reading.source, .relatedProvision, "第1项。"⟩,
       ⟨ageMet.reading.source, .relatedProvision, "年龄单独计算。"⟩,
       ⟨qualified3.reading.source, .relatedProvision, "第3项。"⟩,
       ⟨qualified4.reading.source, .relatedProvision, "第4项。"⟩,
       ⟨qualified5.reading.source, .relatedProvision, "第5项。"⟩,
       ⟨qualified6.reading.source, .relatedProvision, "第6项。"⟩,
       ⟨qualified7.reading.source, .relatedProvision, "第7项。"⟩]
     conclusion := "各项累积，年龄以外的条件也须逐一成立。"
     scopeNote := "不判断第7条禁止情形或任用结果。"
     externalFacts := ["逐项核定事实，兜底项须另核适用依据。"] },
   fun age f => (ageMet.expected age).and (FactStatus.all ((
       qualified1.expected ++ qualified3.expected ++ qualified4.expected ++
       qualified5.expected ++ qualified6.expected ++ qualified7.expected).map f))⟩

theorem qualified_iff (a : Option Nat) (f : Qualification → FactStatus) :
    qualified.expected a f = .established ↔
      ageMet.expected a = .established ∧
      f .national = .established ∧
      f .constitution = .established ∧
      f .political = .established ∧
      f .conduct = .established ∧
      f .knowledge = .established ∧
      f .ability = .established ∧
      f .language = .established ∧
      f .physical = .established ∧
      f .mental = .established ∧
      f .adaptation = .established ∧
      f .other = .established := by
  simp [qualified, qualified1, qualified3, qualified4, qualified5, qualified6, qualified7,
    FactStatus.all, FactStatus.and_eq_established_iff]

theorem age_iff (y : Nat) :
    ageMet.expected (some y) = .established ↔ 23 ≤ y := by
  by_cases h : 23 ≤ y <;> simp [ageMet, h, FactStatus.ofBool]

example :
    qualified.expected (some 22) (fun _ => .established) = .negated ∧
    qualified.expected (some 23) (fun _ => .established) = .established ∧
    qualified.expected (some 24) (fun _ => .established) = .established := by decide

theorem missing_age (f : Qualification → FactStatus) :
    qualified.expected none f = .undetermined ↔
      qualified.expected (some 23) f ≠ .negated := by
  have h (x : FactStatus) : FactStatus.and .undetermined x = .undetermined ↔
      FactStatus.and .established x ≠ .negated := by cases x <;> decide
  exact h _

/-- 第7条任用时的禁止事由。 -/
@[legal_model, legal_non_action] inductive Bar where
  | criminal
  | expelled
  | dismissed
  | longStay | permanent
  | spouseNationality | spouseLong | spousePermanent
  | other
  deriving DecidableEq

@[legal_model] def barred1 : LegalModel (List Bar) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 7, "1.1"⟩,
       "（一）曾因犯罪受过刑事处罚的；"⟩
     methods := [.literal]
     conclusion := "须有因犯罪受刑事处罚的经历。"
     scopeNote := "第7条任用时的禁止事由。" },
   [.criminal]⟩

@[legal_model] def barred1Terms : LegalModel.EnumerationMapping barred1 :=
  { entries := [("曾因犯罪受过刑事处罚", [.criminal])] }

@[legal_model] def barred2 : LegalModel (List Bar) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 7, "1.2"⟩,
       "（二）曾被开除公职的；"⟩
     methods := [.literal]
     conclusion := "开除公职单列。"
     scopeNote := "第7条任用时的禁止事由。" },
   [.expelled]⟩

@[legal_model] def barred2Terms : LegalModel.EnumerationMapping barred2 :=
  { entries := [("曾被开除公职", [.expelled])] }

@[legal_model] def barred3 : LegalModel (List Bar) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 7, "1.3"⟩,
       "（三）曾被国家机关辞退的；"⟩
     methods := [.literal]
     conclusion := "辞退主体须为国家机关。"
     scopeNote := "第7条任用时的禁止事由。" },
   [.dismissed]⟩

@[legal_model] def barred3Terms : LegalModel.EnumerationMapping barred3 :=
  { entries := [("曾被国家机关辞退", [.dismissed])] }

@[legal_model] def barred4 : LegalModel (List Bar) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 7, "1.4"⟩,
       "（四）持有外国长期或者永久居留许可的；"⟩
     methods := [.literal]
     conclusion := "本人现持任一种外国居留许可即属本项。"
     scopeNote := "第7条任用时的禁止事由。" },
   [.longStay, .permanent]⟩

@[legal_model] def barred4Terms : LegalModel.EnumerationMapping barred4 :=
  { entries := [("长期", [.longStay]), ("永久", [.permanent])] }

@[legal_model] def barred5 : LegalModel (List Bar) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 7, "1.5"⟩,
       "（五）配偶具有外国国籍、持有外国长期或者永久居留许可的；"⟩
     methods := [.literal]
     conclusion := "配偶具有外国国籍或持任一种所列外国居留许可分别足够。"
     scopeNote := "第7条任用时的禁止事由。" },
   [.spouseNationality, .spouseLong, .spousePermanent]⟩

@[legal_model] def barred5Terms : LegalModel.EnumerationMapping barred5 :=
  { entries := [("外国国籍", [.spouseNationality]), ("长期", [.spouseLong]), ("永久", [.spousePermanent])] }

@[legal_model] def barred6 : LegalModel (List Bar) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 7, "1.6"⟩,
       "（六）不得任用为驻外外交人员的其他情形。"⟩
     methods := [.literal]
     conclusion := "须另核禁止依据。"
     scopeNote := "第7条任用时的禁止事由。" },
   [.other]⟩

@[legal_model] def barred6Terms : LegalModel.EnumerationMapping barred6 :=
  { entries := [("不得任用为驻外外交人员的其他情形", [.other])] }

@[legal_model] def barred : LegalModel ((Bar → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 7, "1"⟩,
       "有下列情形之一的，不得任用为驻外外交人员："⟩
     methods := [.literal, .systematic]
     supporting := [⟨barred1.reading.source, .relatedProvision, "第1项。"⟩,
       ⟨barred2.reading.source, .relatedProvision, "第2项。"⟩,
       ⟨barred3.reading.source, .relatedProvision, "第3项。"⟩,
       ⟨barred4.reading.source, .relatedProvision, "第4项。"⟩,
       ⟨barred5.reading.source, .relatedProvision, "第5项。"⟩,
       ⟨barred6.reading.source, .relatedProvision, "第6项。"⟩]
     conclusion := "有一项即禁止任用，不以第6条条件欠缺为前提。"
     scopeNote := "不从现在持有推定在任时取得。"
     externalFacts := ["逐项核定事实，兜底项须另核适用依据。"] },
   fun f => ((
       barred1.expected ++ barred2.expected ++ barred3.expected ++
       barred4.expected ++ barred5.expected ++ barred6.expected).map f).foldr FactStatus.or .negated⟩

theorem barred_iff (f : Bar → FactStatus) :
    barred.expected f = .established ↔
      f .criminal = .established ∨
      f .expelled = .established ∨
      f .dismissed = .established ∨
      f .longStay = .established ∨
      f .permanent = .established ∨
      f .spouseNationality = .established ∨
      f .spouseLong = .established ∨
      f .spousePermanent = .established ∨
      f .other = .established := by
  simp [barred, barred1, barred2, barred3, barred4, barred5, barred6,
    either]

/-- 仅核验第6、7条合并筛查结果，不能据此要求任用。 -/
@[legal_model] def screening :
    LegalModel (Option Nat → (Qualification → FactStatus) → (Bar → FactStatus) → FactStatus) :=
  ⟨{ source := barred.reading.source
     methods := [.systematic]
     supporting := [⟨qualified.reading.source, .relatedProvision, "第6条的独立要求。"⟩]
     conclusion := "正面条件齐备且禁止情形全部排除才通过两条筛查。"
     scopeNote := "仅查拟任人员，不作实际任用决定。"
     externalFacts := ["第6、7条各项事实分别核定。"] },
   fun a f g => (qualified.expected a f).and (barred.expected g).not⟩

/-- 本人持外国永久居留许可即不能通过，即使年龄或其他条件未核。 -/
theorem independent_bar (a : Option Nat) (f : Qualification → FactStatus)
    (g : Bar → FactStatus) (p : g .permanent = .established) :
    screening.expected a f g = .negated := by
  have b := (barred_iff g).2 (by simp [p])
  simp only [screening, b]
  cases qualified.expected a f <;> rfl

example : screening.expected (some 23) (fun _ => .established)
    (fun b => if b = .other then .undetermined else .negated) = .undetermined := by decide

/-- 第26条在任驻外外交人员的提前调回事由。 -/
@[legal_model, legal_non_action] inductive Ground where
  | reassigned
  | unable
  | violation | serious
  | nationality | longStay | permanent
  | other
  deriving DecidableEq

@[legal_model] def early1 : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 26, "1.1"⟩,
       "（一）另有工作安排的；"⟩
     methods := [.literal]
     conclusion := "另有工作安排本身足够。"
     scopeNote := "第26条在任驻外外交人员的提前调回事由。" },
   [.reassigned]⟩

@[legal_model] def early1Terms : LegalModel.EnumerationMapping early1 :=
  { entries := [("另有工作安排", [.reassigned])] }

@[legal_model] def early2 : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 26, "1.2"⟩,
       "（二）不能履行职责的；"⟩
     methods := [.literal]
     conclusion := "须核实不能履职。"
     scopeNote := "第26条在任驻外外交人员的提前调回事由。" },
   [.unable]⟩

@[legal_model] def early2Terms : LegalModel.EnumerationMapping early2 :=
  { entries := [("不能履行职责", [.unable])] }

@[legal_model] def early3 : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 26, "1.3"⟩,
       "（三）触犯法律或者严重违纪的；"⟩
     methods := [.literal]
     conclusion := "严重限定违纪，触犯法律另列。"
     scopeNote := "第26条在任驻外外交人员的提前调回事由。" },
   [.violation, .serious]⟩

@[legal_model] def early3Terms : LegalModel.EnumerationMapping early3 :=
  { entries := [("触犯法律", [.violation]), ("严重违纪", [.serious])] }

@[legal_model] def early4 : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 26, "1.4"⟩,
       "（四）配偶取得外国国籍、外国长期或者永久居留许可的；"⟩
     methods := [.literal]
     conclusion := "配偶取得外国国籍或所列任一种外国居留许可分别足够。"
     scopeNote := "第26条在任驻外外交人员的提前调回事由。" },
   [.nationality, .longStay, .permanent]⟩

@[legal_model] def early4Terms : LegalModel.EnumerationMapping early4 :=
  { entries := [("外国国籍", [.nationality]), ("长期", [.longStay]), ("永久", [.permanent])] }

@[legal_model] def early5 : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 26, "1.5"⟩,
       "（五）不宜继续在驻外外交机构工作的其他情形。"⟩
     methods := [.literal]
     conclusion := "须核定其他不宜继续工作的情形。"
     scopeNote := "第26条在任驻外外交人员的提前调回事由。" },
   [.other]⟩

@[legal_model] def early5Terms : LegalModel.EnumerationMapping early5 :=
  { entries := [("不宜继续在驻外外交机构工作的其他情形", [.other])] }

@[legal_model] def early : LegalModel ((Ground → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 26, "1"⟩,
       "驻外外交人员有下列情形之一的，应当提前调回："⟩
     methods := [.literal, .systematic]
     supporting := [⟨early1.reading.source, .relatedProvision, "第1项。"⟩,
       ⟨early2.reading.source, .relatedProvision, "第2项。"⟩,
       ⟨early3.reading.source, .relatedProvision, "第3项。"⟩,
       ⟨early4.reading.source, .relatedProvision, "第4项。"⟩,
       ⟨early5.reading.source, .relatedProvision, "第5项。"⟩]
     conclusion := "任一事由成立即应提前调回。"
     scopeNote := "只判义务，不指定机关，不把应当调回等同于已经离任回国。"
     externalFacts := ["逐项核定事实，兜底项须另核适用依据。"] },
   fun f => ((
       early1.expected ++ early2.expected ++ early3.expected ++
       early4.expected ++ early5.expected).map f).foldr FactStatus.or .negated⟩

theorem early_iff (f : Ground → FactStatus) :
    early.expected f = .established ↔
      f .reassigned = .established ∨
      f .unable = .established ∨
      f .violation = .established ∨
      f .serious = .established ∨
      f .nationality = .established ∨
      f .longStay = .established ∨
      f .permanent = .established ∨
      f .other = .established := by
  simp [early, early1, early2, early3, early4, early5,
    either]

theorem acquisition_pending (x : FactStatus) :
    early.expected (fun g => if g = .permanent then x else .negated) = x := by
  cases x <;> rfl

-- 配偶现持许可与取得时间分别调查，不能拿前一项事实代填后一项。
example : barred.expected (fun b => if b = .spousePermanent then .established else .negated)
      = .established ∧
    early.expected (fun g => if g = .permanent then .undetermined else .negated)
      = .undetermined := by decide

/-- 主体身份。派出部门含外交部时仍按第24条第2款的统称记录。 -/
@[legal_model, legal_non_action] inductive Actor where
  | committee | council | ministry | otherSender | mission | president | sender
  deriving DecidableEq

@[legal_model] def ambassadorDecision : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 16, "1.1"⟩,
       "（一）特命全权大使和代表、副代表为特命全权大使的，由全国人民代表大会常务委员会决定；"⟩
     methods := [.literal]
     conclusion := "包括为特命全权大使的代表和副代表。"
     scopeNote := "只列职务决定机关。" },
   [.committee]⟩

@[legal_model] def ambassadorDecisionTerms : LegalModel.EnumerationMapping ambassadorDecision :=
  { entries := [("全国人民代表大会常务委员会", [.committee])] }

@[legal_model, legal_organization_use] def ambassadorDecisionRefs : OrganizationReferences ambassadorDecisionTerms :=
  ⟨fun a => match a with
    | .committee => some (.organization npcscOrgId)
    | _ => none⟩

@[legal_model] def representativeDecision : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 16, "1.2"⟩,
       "（二）前项之外的代表、副代表，由国务院决定；"⟩
     methods := [.literal]
     conclusion := "仅限第一项之外的代表和副代表。"
     scopeNote := "只列职务决定机关。" },
   [.council]⟩

@[legal_model] def representativeDecisionTerms : LegalModel.EnumerationMapping representativeDecision :=
  { entries := [("国务院", [.council])] }

@[legal_model, legal_organization_use] def representativeDecisionRefs : OrganizationReferences representativeDecisionTerms :=
  ⟨fun a => match a with
    | .council => some (.organization stateCouncilOrgId)
    | _ => none⟩

@[legal_model] def consulGeneralDecision : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 16, "1.3"⟩,
       "（三）总领事，由外交部决定；"⟩
     methods := [.literal]
     conclusion := "总领事的职务决定专属外交部。"
     scopeNote := "只列职务决定机关。" },
   [.ministry]⟩

@[legal_model] def consulGeneralDecisionTerms : LegalModel.EnumerationMapping consulGeneralDecision :=
  { entries := [("外交部", [.ministry])] }

@[legal_model] def departmentDecision : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 16, "1.4"⟩,
       "（四）公使、公使衔参赞、参赞、副总领事以及其他驻外外交人员的职务，由外交部或者其他派出部门决定；"⟩
     methods := [.literal]
     conclusion := "两类主体择一，另查驻外期间的特别规则。"
     scopeNote := "只列职务决定机关。" },
   [.ministry, .otherSender]⟩

@[legal_model] def departmentDecisionTerms : LegalModel.EnumerationMapping departmentDecision :=
  { entries := [("外交部", [.ministry]), ("其他派出部门", [.otherSender])] }

@[legal_model] def missionDecision : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 16, "1.4"⟩,
       "其中，三等秘书、副领事以下职务，在驻外工作期间由驻外外交机构决定。"⟩
     methods := [.literal]
     conclusion := "驻外期间低阶职务由所在机构决定。"
     scopeNote := "只列职务决定机关。" },
   [.mission]⟩

@[legal_model] def missionDecisionTerms : LegalModel.EnumerationMapping missionDecision :=
  { entries := [("驻外外交机构", [.mission])] }

/-- 同一人所任的一项职务。左侧是外交职务，右侧是领事职务。
特命全权大使身份只在代表、副代表分支另查，不从大使衔推定。 -/
@[legal_model] def decision : LegalModel (Option (DiplomaticPost ⊕ ConsularPost) → FactStatus → FactStatus → Option (List Actor)) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 16, "1"⟩,
       "驻外外交人员的职务按照下列权限决定："⟩
     methods := [.literal, .systematic]
     supporting := [⟨ambassadorDecision.reading.source, .relatedProvision, "第一项。"⟩,
       ⟨representativeDecision.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨consulGeneralDecision.reading.source, .relatedProvision, "第三项。"⟩,
       ⟨departmentDecision.reading.source, .relatedProvision, "第四项一般规则。"⟩,
       ⟨missionDecision.reading.source, .relatedProvision, "第四项特别规则。"⟩]
     conclusion := "按两类职务各自的次序理解以下，含三等秘书和副领事。仅这两级及各自下一级须查驻外阶段。"
     scopeNote := "结果为可决定职务的主体备选，缺少影响分流的事实时未定。"
     externalFacts := ["职务、代表或副代表是否为特命全权大使、是否在驻外工作期间。"] },
   fun post ambassador abroad =>
     let junior := match abroad with
       | .established => some missionDecision.expected
       | .negated => some departmentDecision.expected
       | .undetermined => none
     match post with
     | none => none
     | some (.inl .plenipotentiary) => some ambassadorDecision.expected
     | some (.inl .representative) | some (.inl .deputyRepresentative) =>
       match ambassador with
       | .established => some ambassadorDecision.expected
       | .negated => some representativeDecision.expected
       | .undetermined => none
     | some (.inr .consulGeneral) => some consulGeneralDecision.expected
     | some (.inl .third) | some (.inl .attache)
     | some (.inr .viceConsul) | some (.inr .consularAttache) => junior
     | some _ => some departmentDecision.expected⟩

/-- 驻外时特别规则覆盖两个端点和两种随员，不及二等秘书或领事。 -/
theorem mission_iff (p : Option (DiplomaticPost ⊕ ConsularPost)) (a b : FactStatus) :
    decision.expected p a b = some [.mission] ↔ b = .established ∧
      (p = some (.inl .third) ∨ p = some (.inl .attache) ∨
       p = some (.inr .viceConsul) ∨ p = some (.inr .consularAttache)) := by
  rcases p with _ | (d | c)
  · cases a <;> cases b <;> decide
  · cases d <;> cases a <;> cases b <;> decide
  · cases c <;> cases a <;> cases b <;> decide

@[legal_model] def presidential : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 24, "1"⟩,
       "特命全权大使和代表、副代表为特命全权大使的，由中华人民共和国主席根据全国人民代表大会常务委员会的决定派遣和召回。"⟩
     methods := [.literal]
     conclusion := "前者派遣和召回，后者的决定是依据，两者不能互相替代。"
     scopeNote := "仅限本款派遣与召回或调回程序。" },
   [.president, .committee]⟩

@[legal_model] def presidentialTerms : LegalModel.EnumerationMapping presidential :=
  { entries := [("中华人民共和国主席", [.president]), ("全国人民代表大会常务委员会", [.committee])] }

@[legal_model, legal_organization_use] def presidentialRefs : OrganizationReferences presidentialTerms :=
  ⟨fun a => match a with
    | .president => some (.organization presidencyOrgId)
    | .committee => some (.organization npcscOrgId)
    | _ => none⟩

@[legal_model] def representativeTransfer : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 24, "2"⟩,
       "前款以外的代表、副代表，由国务院或者派出部门派遣和调回。"⟩
     methods := [.literal]
     conclusion := "前款外的代表、副代表可由其中之一派遣和调回。"
     scopeNote := "仅限本款派遣与召回或调回程序。" },
   [.council, .sender]⟩

@[legal_model] def representativeTransferTerms : LegalModel.EnumerationMapping representativeTransfer :=
  { entries := [("国务院", [.council]), ("派出部门", [.sender])] }

@[legal_model, legal_organization_use] def representativeTransferRefs : OrganizationReferences representativeTransferTerms :=
  ⟨fun a => match a with
    | .council => some (.organization stateCouncilOrgId)
    | _ => none⟩

@[legal_model] def ordinaryTransfer : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 24, "3"⟩,
       "其他驻外外交人员，由外交部或者其他派出部门派遣和调回。"⟩
     methods := [.literal]
     conclusion := "其他人员可由其中之一派遣和调回。"
     scopeNote := "仅限本款派遣与召回或调回程序。" },
   [.ministry, .otherSender]⟩

@[legal_model] def ordinaryTransferTerms : LegalModel.EnumerationMapping ordinaryTransfer :=
  { entries := [("外交部", [.ministry]), ("其他派出部门", [.otherSender])] }

/-- 第一分量为派遣和召回或调回主体备选，第二分量为本条明定的决定依据机关。
主席路径用召回，其余路径用调回。空依据表只表示本条未列该前置决定。 -/
@[legal_model] def transfer : LegalModel (Option (DiplomaticPost ⊕ ConsularPost) → FactStatus → Option (List Actor × List Actor)) :=
  ⟨{ source := presidential.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨representativeTransfer.reading.source, .relatedProvision, "第二款另列派出部门。"⟩,
       ⟨ordinaryTransfer.reading.source, .relatedProvision, "第三款其余人员。"⟩]
     conclusion := "第一款按执行主体和决定依据分列。后两款列举备选主体，不沿用第16条驻外阶段的例外。"
     scopeNote := "不推定有关决定已作出或程序已完成。"
     externalFacts := ["已核定职务及代表、副代表的特命全权大使身份。"] },
   fun post ambassador =>
     let special := some (presidential.expected.take 1, presidential.expected.drop 1)
     match post with
     | none => none
     | some (.inl .plenipotentiary) => special
     | some (.inl .representative) | some (.inl .deputyRepresentative) =>
       match ambassador with
       | .established => special
       | .negated => some (representativeTransfer.expected, [])
       | .undetermined => none
     | some _ => some (ordinaryTransfer.expected, [])⟩

theorem presidential_iff (p : Option (DiplomaticPost ⊕ ConsularPost)) (a b : FactStatus) :
    transfer.expected p a = some ([.president], [.committee]) ↔
      decision.expected p a b = some [.committee] := by
  rcases p with _ | (d | c)
  · cases a <;> cases b <;> decide
  · cases d <;> cases a <;> cases b <;> decide
  · cases c <;> cases a <;> cases b <;> decide

theorem representative_routes (d : DiplomaticPost)
    (h : d = .representative ∨ d = .deputyRepresentative) (b : FactStatus) :
    decision.expected (some (.inl d)) .negated b = some [.council] ∧
    transfer.expected (some (.inl d)) .negated = some ([.council, .sender], []) ∧
    decision.expected (some (.inl d)) .undetermined b = none ∧
    transfer.expected (some (.inl d)) .undetermined = none := by
  rcases h with rfl | rfl <;> cases b <;> decide

theorem unknown_route (p : Option (DiplomaticPost ⊕ ConsularPost)) (a b : FactStatus) :
    (transfer.expected p a = none ↔ p = none ∨
      (a = .undetermined ∧ (p = some (.inl .representative) ∨
        p = some (.inl .deputyRepresentative)))) ∧
    (decision.expected p a b = none ↔ transfer.expected p a = none ∨
      (b = .undetermined ∧ decision.expected p a .established = some [.mission])) := by
  rcases p with _ | (d | c)
  · cases b <;> cases a <;> decide
  · cases d <;> cases a <;> cases b <;> decide
  · cases c <;> cases a <;> cases b <;> decide

/-- 总领事职务决定与派遣范围不同，副领事在驻外期间也不由驻外机构派遣。 -/
theorem consular_routes (c : ConsularPost) (a b : FactStatus) :
    (decision.expected (some (.inr c)) a b = some [.ministry] ↔ c = .consulGeneral) ∧
    transfer.expected (some (.inr c)) a = some ([.ministry, .otherSender], []) := by
  cases c <;> cases a <;> cases b <;> decide

/-- 第20条第1款的处分种类。 -/
@[legal_model, legal_non_action] inductive Sanction where
  | demotion | removal
  deriving DecidableEq

@[legal_model] def sanctions : LegalModel (List Sanction) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 20, "1"⟩,
       "降级、撤职处分"⟩
     methods := [.literal]
     conclusion := "两类处分各自足够。"
     scopeNote := "处分事实与衔级降低分查。" },
   [.demotion, .removal]⟩

@[legal_model] def sanctionsTerms : LegalModel.EnumerationMapping sanctions :=
  { entries := [("降级", [.demotion]), ("撤职", [.removal])] }

@[legal_model] def lower : LegalModel (Option Rank → (Sanction → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 20, "1"⟩,
       "驻外外交人员受到降级、撤职处分的，应当按照规定降低衔级。降低衔级不适用于随员衔。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨sanctions.reading.source, .relatedProvision, "触发处分范围。"⟩]
     conclusion := "随员衔排除降低。其他衔级在降级或撤职处分成立时应当降低。"
     scopeNote := "限第1款义务，不计算降低幅度。"
     externalFacts := ["实际外交衔级和所受处分。"] },
   fun rank f =>
     let trigger := (sanctions.expected.map f).foldr FactStatus.or .negated
     trigger.and (match rank with
       | none => .undetermined
       | some .attache => .negated
       | some _ => .established)⟩

theorem lower_iff (r : Rank) (f : Sanction → FactStatus) :
    lower.expected (some r) f = .established ↔
      (f .demotion = .established ∨ f .removal = .established) ∧ r ≠ .attache := by
  cases r <;> simp [lower, sanctions, FactStatus.and_eq_established_iff, either]

theorem rank_limits (f : Sanction → FactStatus) :
    lower.expected (some .attache) f = .negated ∧
    (lower.expected none f = .negated ↔ f .demotion = .negated ∧ f .removal = .negated) ∧
    lower.expected none f ≠ .established := by
  simp only [lower, sanctions, List.map, List.foldr]
  cases f .demotion <;> cases f .removal <;> decide

@[legal_model] def departure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 20, "2"⟩,
       "驻外外交人员离任回国，其衔级相应终止。从事外交工作确有需要的，可以保留。具体办法由外交部会同国务院有关部门另行规定。"⟩
     methods := [.literal]
     conclusion := "离任并回国才触发原则终止。确有外交工作需要时允许保留，不能推定已保留。"
     scopeNote := "依次报告终止一般规则的触发与可保留资格，不判断另定办法下的最终结果。"
     externalFacts := ["离任、回国、从事外交工作确有需要。"] },
   fun left returned need =>
     let endRule := left.and returned
     (endRule, endRule.and need)⟩

theorem departure_iff (l r n : FactStatus) :
    ((departure.expected l r n).1 = .established ↔ l = .established ∧ r = .established) ∧
    ((departure.expected l r n).2 = .established ↔
      l = .established ∧ r = .established ∧ n = .established) := by
  simp [departure, FactStatus.and_eq_established_iff, and_assoc]

theorem retention_open (n : FactStatus) :
    departure.expected .established .established n = (.established, n) := by
  cases n <;> rfl

@[legal_model] def actingBasis : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 22, "1"⟩,
       "馆长缺位或者因故不能执行职务时，由被指定的人员代理馆长行使职责。"⟩
     methods := [.literal]
     conclusion := "缺位或因故不能履职满足其一即可，但代行者必须是被指定人员。"
     scopeNote := "只核验该人员的代理依据，不据此授予馆长职务。"
     externalFacts := ["馆长缺位、因故不能履职及该人是否被指定。"] },
   fun vacant unable designated => (vacant.or unable).and designated⟩

theorem actingBasis_iff (v u d : FactStatus) :
    actingBasis.expected v u d = .established ↔
      (v = .established ∨ u = .established) ∧ d = .established := by
  simp only [actingBasis, FactStatus.and_eq_established_iff, either]

/-- 另查证据的一致性。缺位与在任者不能履职同时确证时，须先厘清事实。 -/
@[legal_model] def acting : LegalModel (FactStatus × FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := actingBasis.reading.source
     methods := [.literal]
     conclusion := "事实一致时按代理要件判断。"
     assumptions := ["不能履职指在任馆长，同一时点不可能既缺位又有在任者。"]
     scopeNote := "输入冲突只表明证据待核，不另设代理条件。" },
   fun facts d => if facts.1 = .established ∧ facts.2 = .established then .undetermined
                  else actingBasis.expected facts.1 facts.2 d⟩

theorem acting_conflict (d : FactStatus) :
    acting.expected (.established, .established) d = .undetermined ∧
    acting.expected (.established, .negated) d = d ∧
    acting.expected (.negated, .established) d = d := by
  cases d <;> decide

@[legal_model] def adjustment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_054", "2010-01-01", 25, "1"⟩,
       "驻外外交人员实行任期制度。根据工作需要，经派出部门批准，驻外外交人员的任职期限可以适当缩短或者延长。"⟩
     methods := [.literal]
     conclusion := "缩短与延长均须工作需要、派出部门批准且调整适当。"
     scopeNote := "只核验所拟调整是否符合本条，不设固定期限或推定实际调整。"
     externalFacts := ["工作需要、派出部门对本次调整的批准和调整适当性。"] },
   fun need approved appropriate => (need.and approved).and appropriate⟩

theorem adjustment_iff (w a p : FactStatus) :
    adjustment.expected w a p = .established ↔
      w = .established ∧ a = .established ∧ p = .established := by
  simp [adjustment, FactStatus.and_eq_established_iff, and_assoc]

/-- 第26条另有安排已经查实，即使第25条的任期调整未经批准，调回义务仍成立。 -/
theorem recall_independent (g : Ground → FactStatus) (w p : FactStatus)
    (h : g .reassigned = .established) :
    early.expected g = .established ∧ adjustment.expected w .negated p = .negated := by
  exact ⟨(early_iff g).2 (.inl h), by cases w <;> cases p <;> rfl⟩

-- 机关身份回归。两条中的同名机关须指向同一登记，主席不能混同决定机关。
example :
    ambassadorDecisionRefs.referent .committee = some (.organization npcscOrgId) ∧
    presidentialRefs.referent .committee = some (.organization npcscOrgId) ∧
    presidentialRefs.referent .president = some (.organization presidencyOrgId) ∧
    representativeDecisionRefs.referent .council = some (.organization stateCouncilOrgId) ∧
    representativeTransferRefs.referent .council = some (.organization stateCouncilOrgId) := by
  decide

-- 法源定位回归。条号错移不会改变计算值，故另核各组主引与分项的位置。
example :
    [qualified.reading.source.provision,
     qualified1.reading.source.provision,
     ageMet.reading.source.provision,
     qualified3.reading.source.provision,
     qualified4.reading.source.provision,
     qualified5.reading.source.provision,
     qualified6.reading.source.provision,
     qualified7.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(6, "1"), (6, "1.1"), (6, "1.2"), (6, "1.3"), (6, "1.4"), (6, "1.5"), (6, "1.6"), (6, "1.7")] := by decide

example :
    [barred.reading.source.provision,
     barred1.reading.source.provision,
     barred2.reading.source.provision,
     barred3.reading.source.provision,
     barred4.reading.source.provision,
     barred5.reading.source.provision,
     barred6.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(7, "1"), (7, "1.1"), (7, "1.2"), (7, "1.3"), (7, "1.4"), (7, "1.5"), (7, "1.6")] := by decide

example :
    [early.reading.source.provision,
     early1.reading.source.provision,
     early2.reading.source.provision,
     early3.reading.source.provision,
     early4.reading.source.provision,
     early5.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(26, "1"), (26, "1.1"), (26, "1.2"), (26, "1.3"), (26, "1.4"), (26, "1.5")] := by decide

example :
    [decision.reading.source.provision,
     ambassadorDecision.reading.source.provision,
     representativeDecision.reading.source.provision,
     consulGeneralDecision.reading.source.provision,
     departmentDecision.reading.source.provision,
     missionDecision.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(16, "1"), (16, "1.1"), (16, "1.2"), (16, "1.3"), (16, "1.4"), (16, "1.4")] := by decide

example :
    [presidential.reading.source.provision,
     representativeTransfer.reading.source.provision,
     ordinaryTransfer.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(24, "1"), (24, "2"), (24, "3")] := by decide

example :
    [sanctions.reading.source.provision,
     lower.reading.source.provision,
     departure.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(20, "1"), (20, "1"), (20, "2")] := by decide

example :
    [actingBasis.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(22, "1")] := by decide

example :
    [adjustment.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(25, "1")] := by decide

end CnLaw.Semantics.DiplomaticPersonnel.Posting

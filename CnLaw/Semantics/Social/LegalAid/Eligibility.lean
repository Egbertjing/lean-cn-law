import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 刑事辩护通知、指派资格与援助期间的义务
《中华人民共和国法律援助法》2021-08-20 通过，2022-01-01 施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202504/t20250402_4053713.html
第25至27条分别核对通知依据、收到通知后的资历要求、通知时的委托权。
第44条第2款核对实际先行援助后的补办，第20、63条区分人员禁令和处罚事由。
同一案件按同一时点核实事实。未核定或证据冲突的事实输入未定。
-/

namespace CnLaw.Semantics.Social.LegalAid.Eligibility
open CnLaw CnLaw.Organization

@[legal_auxiliary "将三值析取展开为至少一个输入已确认，便于逐项核验"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 各项可以重合。末项须有另行核明的法律法规依据。 -/
@[legal_model, legal_non_action] inductive Ground where
  | minor | disability | recognition | sentence | review | absentTrial | residual
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1"⟩, "下列人员之一"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1.1"⟩,
         "（一）未成年人；"⟩, .relatedProvision, "年龄。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1.2"⟩,
         "（二）视力、听力、言语残疾人；"⟩, .relatedProvision, "三类残疾。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1.3"⟩,
         "（三）不能完全辨认自己行为的成年人；"⟩, .relatedProvision, "成年及辨认能力。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1.4"⟩,
         "（四）可能被判处无期徒刑、死刑的人；"⟩, .relatedProvision, "可能刑罚。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1.5"⟩,
         "（五）申请法律援助的死刑复核案件被告人；"⟩, .relatedProvision, "复核身份及申请。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1.6"⟩,
         "（六）缺席审判案件的被告人；"⟩, .relatedProvision, "缺席审判身份。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1.7"⟩,
         "（七）法律法规规定的其他人员。"⟩, .relatedProvision, "法律法规依据。"⟩]
     conclusion := "六项具体情形与法律法规规定的其他人员并列，任一项足以命中人员范围。"
     scopeNote := "仅列第一款人员范围，不推定已经通知。" },
   [.minor, .disability, .recognition, .sentence, .review, .absentTrial, .residual]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [
      ("未成年人", [.minor]),
      ("视力、听力、言语残疾人", [.disability]),
      ("不能完全辨认自己行为的成年人", [.recognition]),
      ("可能被判处无期徒刑、死刑的人", [.sentence]),
      ("申请法律援助的死刑复核案件被告人", [.review]),
      ("缺席审判案件的被告人", [.absentTrial]),
      ("法律法规规定的其他人员", [.residual])] }

/-- 同一刑事案件犯罪嫌疑人或被告人。第三、五、六项的身份按完整条件核实。
第四项单独核实，不从复核身份反推。申请指该被告人申请法律援助。 -/
@[legal_model] structure Defense where
  retained : FactStatus
  minor : FactStatus
  vision : FactStatus
  hearing : FactStatus
  speech : FactStatus
  adultWithLimitedRecognition : FactStatus
  possibleLife : FactStatus
  possibleDeath : FactStatus
  reviewDefendant : FactStatus
  applied : FactStatus
  absentDefendant : FactStatus
  otherByLaw : FactStatus

/-- 未成年人和第三项成年人同时获肯定时，人员记录自相矛盾。 -/
@[legal_model] def mandatory : LegalModel (Defense → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 25, "1"⟩,
        "刑事案件的犯罪嫌疑人、被告人属于下列人员之一，没有委托辩护人的，人民法院、人民检察院、公安机关应当通知法律援助机构指派律师担任辩护人："⟩
     methods := [.literal]
     supporting := grounds.reading.supporting
     conclusion := "未委托且符合至少一项时，办案的法院、检察院或公安机关应通知机构指派辩护律师。"
     scopeNote := "仅核法定办案机关的通知义务，不判具体管辖。"
     assumptions := ["年龄记录相互矛盾时暂停判断。"]
     externalFacts := ["委托状况、各项身份、刑罚可能性、申请及兜底依据。"] },
   fun d =>
     let applies : Ground → FactStatus
       | .minor => d.minor
       | .disability => d.vision.or (d.hearing.or d.speech)
       | .recognition => d.adultWithLimitedRecognition
       | .sentence => d.possibleLife.or d.possibleDeath
       | .review => d.reviewDefendant.and d.applied
       | .absentTrial => d.absentDefendant
       | .residual => d.otherByLaw
     if d.minor = .established ∧ d.adultWithLimitedRecognition = .established then .undetermined
     else d.retained.not.and (grounds.expected.foldr (fun g rest => (applies g).or rest) .negated)⟩

theorem mandatory_iff (d : Defense) :
    mandatory.expected d = .established ↔
      ¬ (d.minor = .established ∧ d.adultWithLimitedRecognition = .established) ∧
      d.retained = .negated ∧
      (d.minor = .established ∨ d.vision = .established ∨ d.hearing = .established ∨
       d.speech = .established ∨ d.adultWithLimitedRecognition = .established ∨
       d.possibleLife = .established ∨ d.possibleDeath = .established ∨
       (d.reviewDefendant = .established ∧ d.applied = .established) ∨
       d.absentDefendant = .established ∨ d.otherByLaw = .established) := by
  have hn : d.retained.not = .established ↔ d.retained = .negated := by
    cases d.retained <;> decide
  simp only [mandatory, grounds, List.foldr]
  split <;> simp_all [FactStatus.and_eq_established_iff, either, or_assoc]

/-- 第二款仅问法院能否依该款通知。普通程序被告人身份另核。 -/
@[legal_model] def discretionary : LegalModel (Defense → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 25, "2"⟩,
        "其他适用普通程序审理的刑事案件，被告人没有委托辩护人的，人民法院可以通知法律援助机构指派律师担任辩护人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨mandatory.reading.source, .relatedProvision, "其他案件排除第一款应当通知的情形。"⟩]
     conclusion := "普通程序被告人未委托且排除第一款时，法院可通知。"
     scopeNote := "不据此赋予检察院或公安机关同一裁量权。" },
   fun d ordinary =>
     if d.minor = .established ∧ d.adultWithLimitedRecognition = .established then .undetermined
     else (mandatory.expected d).not.and (ordinary.and d.retained.not)⟩

theorem court_route (d : Defense) (ordinary : FactStatus) :
    discretionary.expected d ordinary = .established ↔
      mandatory.expected d = .negated ∧ ordinary = .established ∧ d.retained = .negated := by
  simp only [discretionary]
  split
  · rename_i h
    simp [mandatory, h]
  · simp only [FactStatus.and_eq_established_iff]
    cases mandatory.expected d <;> cases d.retained <;> simp [FactStatus.not]

theorem review_application (a : FactStatus) :
    let d : Defense := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .established, a, .negated, .negated⟩
    mandatory.expected d = a ∧
      mandatory.expected { d with hearing := .established } = .established := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem open_residual (o : FactStatus) :
    let d : Defense := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, o⟩
    mandatory.expected d = o ∧ discretionary.expected d .established = o.not := by
  cases o <;> exact ⟨rfl, rfl⟩


theorem inconsistent_age (d : Defense) (o : FactStatus) (h : d.minor = .established)
    (k : d.adultWithLimitedRecognition = .established) :
    mandatory.expected d = .undetermined ∧ discretionary.expected d o = .undetermined := by
  simp [mandatory, discretionary, h, k]

/-- 第一值为特别资历义务，第二值为在该义务下候选律师年限不足。
年限取已核满的相关执业周年数，缺证不填零。 -/
@[legal_model] def experience :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 26, "1"⟩,
        "对可能被判处无期徒刑、死刑的人，以及死刑复核案件的被告人，法律援助机构收到人民法院、人民检察院、公安机关通知后，应当指派具有三年以上相关执业经历的律师担任辩护人。"⟩
     methods := [.literal]
     conclusion := "机构收到法定机关通知后，两类重刑可能性或死刑复核被告人身份均触发特别要求。以上含三年。"
     scopeNote := "只查拟指派律师的年限，不判断通知是否应发或是否实际指派。"
     externalFacts := ["无期、死刑可能性，复核身份，机构收悉法定通知，按适用规则认定的相关经历。"] },
   fun life death review received years =>
     let duty := received.and (life.or (death.or review))
     let short := match years with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (n < 3))
     (duty, duty.and short)⟩

theorem experience_iff (l d r n : FactStatus) (y : Option Nat) :
    (experience.expected l d r n y).1 = .established ↔
      n = .established ∧ (l = .established ∨ d = .established ∨ r = .established) := by
  simp only [experience, FactStatus.and_eq_established_iff, either]

theorem shortfall_iff (l d r n : FactStatus) (y : Nat) :
    (experience.expected l d r n (some y)).2 = .established ↔
      (n = .established ∧ (l = .established ∨ d = .established ∨ r = .established)) ∧
      y ≤ 2 := by
  simp only [experience, FactStatus.and_eq_established_iff, either]
  by_cases h : y < 3
  · simp [h, FactStatus.ofBool, show y ≤ 2 by omega]
  · simp [h, FactStatus.ofBool, show ¬ y ≤ 2 by omega]

theorem review_years (l d : FactStatus) :
    let check := experience.expected l d .established .established
    check (some 2) = (.established, .established) ∧
    check (some 3) = (.established, .negated) ∧
    check (some 4) = (.established, .negated) ∧
    check none = (.established, .undetermined) := by
  cases l <;> cases d <;> decide

theorem missing_years (l d r n : FactStatus) :
    (experience.expected l d r n none).2 = .undetermined ↔
      n ≠ .negated ∧ (l ≠ .negated ∨ d ≠ .negated ∨ r ≠ .negated) := by
  cases l <;> cases d <;> cases r <;> cases n <;> decide

/-- 同一通知中对委托权的干预。通知既可来自强制路径，也可来自裁量路径。 -/
@[legal_model] def interference : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 27, "1"⟩,
        "人民法院、人民检察院、公安机关通知法律援助机构指派律师担任辩护人时，不得限制或者损害犯罪嫌疑人、被告人委托辩护人的权利。"⟩
     methods := [.literal]
     conclusion := "法定机关实际通知时，限制或损害委托辩护权任一成立便触犯禁令。"
     scopeNote := "只核通知时的行为，不以机构已经收到为前提。" },
   fun notified restrict harm => notified.and (restrict.or harm)⟩

theorem interference_iff (n r h : FactStatus) :
    interference.expected n r h = .established ↔
      n = .established ∧ (r = .established ∨ h = .established) := by
  simp only [interference, FactStatus.and_eq_established_iff, either]

/-- 已实际先行提供后，分别检查受援人有无按时补办手续、补充材料。 -/
@[legal_model] def outstanding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 44, "2"⟩,
        "法律援助机构先行提供法律援助的，受援人应当及时补办有关手续，补充有关材料。"⟩
     methods := [.literal]
     conclusion := "实际先行提供触发补办与补充义务，任一项未及时完成便有欠缺。"
     scopeNote := "分别输出两项欠缺，未届限且尚不能判断是否及时的输入未定。"
     externalFacts := ["是否已先行提供，各项应办内容是否按适用时限完成。"] },
   fun provided formalities materials =>
     (provided.and formalities.not, provided.and materials.not)⟩

theorem outstanding_iff (p f m : FactStatus) :
    ((outstanding.expected p f m).1 = .established ∨
     (outstanding.expected p f m).2 = .established) ↔
      p = .established ∧ (f = .negated ∨ m = .negated) := by
  cases p <;> cases f <;> cases m <;> decide

theorem papers_only (f : FactStatus) :
    outstanding.expected .established f .established = (f.not, .negated) ∧
    outstanding.expected .established f .undetermined = (f.not, .undetermined) := by
  cases f <;> decide

/-- 先核行为人身份。收取事实与财物是否来自受援人分别取证。 -/
@[legal_model] def collection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 20, "1"⟩,
        "法律援助人员应当恪守职业道德和执业纪律，不得向受援人收取任何财物。"⟩
     methods := [.literal]
     conclusion := "法律援助人员向受援人收取财物即触犯禁令，不设金额门槛。"
     scopeNote := "仅判断本条收取财物禁令，主体未确认适格时不作判断。" },
   fun staff took fromRecipient =>
     if staff = .established then took.and fromRecipient else .undetermined⟩

theorem collection_iff (s t r : FactStatus) :
    collection.expected s t r = .established ↔
      s = .established ∧ t = .established ∧ r = .established := by
  cases s <;> simp [collection, FactStatus.and_eq_established_iff]

/-- 只核第（三）项处罚事由，不推定其他主体免责或决定具体处罚。 -/
@[legal_model] def sanctionGround :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 63, "1.3"⟩,
        "（三）收取受援人财物；"⟩
     methods := [.systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 63, "1"⟩,
         "律师、基层法律服务工作者有下列情形之一的，由司法行政部门依法给予处罚："⟩, .relatedProvision, "处罚主体和对象。"⟩,
       ⟨collection.reading.source, .relatedProvision, "核同一次向受援人收取财物的行为。"⟩]
     conclusion := "律师或基层法律服务工作者提供援助时收取受援人财物，构成司法行政部门依法处罚的列明事由。"
     scopeNote := "只核第20条与本项交集，其他身份或身份未核均不作处罚评价。" },
   fun staff professional took fromRecipient =>
     if professional = .established then collection.expected staff took fromRecipient
     else .undetermined⟩

theorem sanction_iff (s p t r : FactStatus) :
    sanctionGround.expected s p t r = .established ↔
      p = .established ∧ s = .established ∧ t = .established ∧ r = .established := by
  cases p <;> simp [sanctionGround, collection_iff]

theorem other_staff (p : FactStatus) (h : p ≠ .established) :
    collection.expected .established .established .established = .established ∧
    sanctionGround.expected .established p .established .established = .undetermined := by
  simp [sanctionGround, h, collection, FactStatus.and]

-- 逐项核对条款路径，避免移动引文时改变依据而计算结果保持不变。
example :
    ([grounds.reading.source, mandatory.reading.source, discretionary.reading.source,
      experience.reading.source, interference.reading.source, outstanding.reading.source,
      collection.reading.source, sanctionGround.reading.source] ++
      grounds.reading.supporting.map (·.source) ++ sanctionGround.reading.supporting.map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(25, "1"), (25, "1"), (25, "2"), (26, "1"), (27, "1"), (44, "2"), (20, "1"),
     (63, "1.3"), (25, "1.1"), (25, "1.2"), (25, "1.3"), (25, "1.4"), (25, "1.5"),
     (25, "1.6"), (25, "1.7"), (63, "1"), (20, "1")] := by rfl

end CnLaw.Semantics.Social.LegalAid.Eligibility

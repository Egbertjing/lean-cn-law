import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国教师法》高校教师资格申请、工资保障与履职责任
2009-08-27 修正施行。https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2014/05/1601761496653503.htm

第11、13条查同一公民的高校申请，第7、25、38条区分个人工资与群体平均，
第37条逐事核查处分或解聘事由及刑责转引。事实未定保留第三值。
-/

namespace CnLaw.Semantics.Teachers.RightsDuties
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的肯定条件"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 高校教师资格的毕业学历类别。 -/
@[legal_model, legal_non_action] inductive Diploma where
  | postgraduate
  | undergraduate
  deriving DecidableEq

@[legal_model] def diplomas : LegalModel (List Diploma) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 11, "1.5"⟩,
        "研究生或者大学本科毕业学历"⟩
     methods := [.literal]
     conclusion := "分别核实两类毕业学历。"
     scopeNote := "仅限高等学校教师资格，不以学位替代学历。" },
   [.postgraduate, .undergraduate]⟩

@[legal_model] def diplomaTerms : LegalModel.EnumerationMapping diplomas where
  entries := [("研究生", [.postgraduate]), ("大学本科毕业学历", [.undergraduate])]

/-- 同一申请人可同时具备两类学历，各自核实。 -/
@[legal_model] def educated : LegalModel ((Diploma → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 11, "1.5"⟩,
        "取得高等学校教师资格，应当具备研究生或者大学本科毕业学历；"⟩
     methods := [.literal]
     conclusion := "任一毕业学历核实即可满足本项。"
     scopeNote := "仅核学历，不判断能否取得资格。"
     externalFacts := ["各类毕业学历的核定结果。"] },
   fun evidence => diplomas.expected.foldr (fun d rest => (evidence d).or rest) .negated⟩

@[legal_model] def examRequired : LegalModel ((Diploma → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 11, "2"⟩,
        "不具备本法规定的教师资格学历的公民，申请获取教师资格，必须通过国家教师资格考试。"⟩
     methods := [.systematic]
     supporting := [⟨educated.reading.source, .relatedProvision, "高校学历条件。"⟩]
     conclusion := "申请且欠缺相应学历时，本款要求通过国家教师资格考试。"
     scopeNote := "只核本款要求，不推断实际报考资格或其他考试要求。"
     externalFacts := ["公民的高校学历证据及是否申请。"] },
   fun e applied => applied.and (educated.expected e).not⟩

theorem exam_required_iff (e : Diploma → FactStatus) (a : FactStatus) :
    examRequired.expected e a = .established ↔ a = .established ∧
      e .postgraduate = .negated ∧ e .undergraduate = .negated := by
  simp only [examRequired, FactStatus.and_eq_established_iff, educated, diplomas, List.foldr]
  cases e .postgraduate <;> cases e .undergraduate <;> simp [FactStatus.or, FactStatus.not]

@[legal_model] def recognition :
    LegalModel ((Diploma → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 13, "2"⟩,
        "具备本法规定的学历或者经国家教师资格考试合格的公民，要求有关部门认定其教师资格的，有关部门应当依照本法规定的条件予以认定。"⟩
     methods := [.systematic]
     supporting := [⟨educated.reading.source, .relatedProvision, "高校学历条件。"⟩]
     conclusion := "向有关部门提出认定请求，学历或国考合格至少一项成立，触发依法按条件认定的职责。"
     scopeNote := "不预测认定结果，不判定机关管辖。"
     externalFacts := ["公民的学历、国考合格情况及是否向有关部门提出认定请求。"] },
   fun e passed requested => requested.and ((educated.expected e).or passed)⟩

theorem recognition_iff (e : Diploma → FactStatus) (p r : FactStatus) :
    recognition.expected e p r = .established ↔ r = .established ∧
      ((e .postgraduate = .established ∨ e .undergraduate = .established) ∨ p = .established) := by
  simp [recognition, educated, diplomas, FactStatus.and_eq_established_iff, or_yes]

theorem exam_controls_request (e : Diploma → FactStatus) (p : FactStatus)
    (h : examRequired.expected e .established = .established) :
    recognition.expected e p .established = p := by
  obtain ⟨_, hg, hu⟩ := (exam_required_iff e _).mp h
  simp only [recognition, educated, diplomas, List.foldr, hg, hu]
  cases p <;> rfl

/-- 已届支付时点的同一笔工资。金额单位为分，累计实付只计截至该时点的部分。 -/
@[legal_model] def shortfall : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 7, "1.4"⟩,
        "按时获取工资报酬"⟩
     methods := [.literal]
     conclusion := "截至应付时点，归属该笔的实付不足应付时，按时获酬权存在未满足部分。"
     scopeNote := "只核支付差额，不确定应付日期、拖欠定性或后续清偿。"
     externalFacts := ["已确认适用本法的教师，结算口径一致的应付和按时实付金额。"] },
   fun due paid => match due, paid with
   | some d, some p => .ofBool (decide (p < d))
   | _, _ => .undetermined⟩

theorem pay_boundary (n : Nat) :
    shortfall.expected (some n) (some n) = .negated ∧
    shortfall.expected (some (n+1)) (some n) = .established ∧
    shortfall.expected (some n) (some (n+1)) = .negated := by
  simp [shortfall, FactStatus.ofBool, show ¬ n + 1 < n by omega]

theorem missing_pay (x : Option Nat) :
    shortfall.expected none x = .undetermined ∧ shortfall.expected x none = .undetermined := by
  cases x <;> exact ⟨rfl, rfl⟩

/-- 每组用工资总分数和人数表示精确均值。未核实或人数为零时不可比。 -/
@[legal_model] def averageFloor :
    LegalModel (Option (Nat × Nat) → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 25, "1"⟩,
        "教师的平均工资水平应当不低于或者高于国家公务员的平均工资水平"⟩
     methods := [.literal]
     conclusion := "不低于包含相等，高于落在不低于之内。正人数下交叉相乘比较。"
     scopeNote := "只比较同期可比群体，不推定个人底薪或逐步提高的履行情况。"
     externalFacts := ["教师和国家公务员同口径工资总额及人数，不可比时传入空值。"] },
   fun teachers officials => match teachers, officials with
   | some (t, n+1), some (c, m+1) => .ofBool (decide (c * (n+1) ≤ t * (m+1)))
   | _, _ => .undetermined⟩

theorem average_boundary (x n m : Nat) :
    averageFloor.expected (some (x*(n+1), n+1)) (some (x*(m+1), m+1)) = .established ∧
    averageFloor.expected (some (x*(n+1), n+1)) (some (x*(m+1)+1, m+1)) = .negated ∧
    averageFloor.expected (some (x*(n+1)+1, n+1)) (some (x*(m+1), m+1)) = .established := by
  simp only [averageFloor, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm x (m+1) (n+1)]
  simp [FactStatus.ofBool, Nat.not_le.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos n))]

theorem incomparable (x : Option (Nat × Nat)) (s : Nat) :
    averageFloor.expected none x = .undetermined ∧ averageFloor.expected x none = .undetermined ∧
    averageFloor.expected (some (s, 0)) x = .undetermined ∧
    averageFloor.expected x (some (s, 0)) = .undetermined := by
  rcases x with _ | ⟨_, _ | _⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 两名教师中一人到期未领，另一人领取两倍基准，群体均值仍可达标。 -/
theorem average_masks_shortfall (x : Nat) :
    averageFloor.expected (some ((x+1)*2, 2)) (some (x+1, 1)) = .established ∧
    shortfall.expected (some (x+1)) (some 0) = .established := by
  simp [averageFloor, shortfall, FactStatus.ofBool]

@[legal_model] def correction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 38, "1"⟩,
        "地方人民政府对违反本法规定，拖欠教师工资或者侵犯教师其他合法权益的，应当责令其限期改正。"⟩
     methods := [.literal]
     conclusion := "违反本法且存在拖欠工资或侵犯其他合法权益，触发地方人民政府责令限期改正的职责。"
     scopeNote := "只查第一款。事由不成立不表示免责，不推断第二款挪用经费。"
     externalFacts := ["同一事项是否违反本法、拖欠教师工资、侵犯教师其他合法权益。"] },
   fun violation arrears other => violation.and (arrears.or other)⟩

theorem correction_iff (v a o : FactStatus) :
    correction.expected v a o = .established ↔ v = .established ∧
      (a = .established ∨ o = .established) := by
  simp only [correction, FactStatus.and_eq_established_iff, or_yes]

theorem pending_arrears (v : FactStatus) :
    correction.expected .established .undetermined .negated = .undetermined ∧
    correction.expected v .undetermined .established = v := by
  cases v <;> exact ⟨rfl, rfl⟩

/-! 第37条。只在同一事实单元内组合要件。教育不改和恶劣影响各有自己的归属。 -/

@[legal_model] def failure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1.1"⟩,
        "故意不完成教育教学任务给教育教学工作造成损失的"⟩
     methods := [.literal]
     conclusion := "须有故意不完成和由不完成造成的损失。"
     scopeNote := "只查第一项。"
     externalFacts := ["是否故意不完成任务，任务未完成与教育教学工作损失的因果事实。"] },
   FactStatus.and⟩

@[legal_model] def punishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1.2"⟩,
        "体罚学生，经教育不改的"⟩
     methods := [.literal]
     conclusion := "第二项要求体罚学生且经教育仍不改。"
     scopeNote := "只查本项，不判断其他依据的处理。"
     externalFacts := ["行为是否属于体罚学生，针对该行为经教育不改是否成立。"] },
   FactStatus.and⟩

@[legal_model] structure Conduct where
  poorCharacter : FactStatus
  insult : FactStatus
  adverseImpact : FactStatus

/-- true 表示两者兼具，false 表示择一。两种假设均要求影响恶劣。 -/
@[legal_model] def misconduct : LegalModel (Bool → Conduct → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1.3"⟩,
        "品行不良、侮辱学生，影响恶劣的。"⟩
     methods := [.literal]
     conclusion := "顿号前后按合取或列举分别试算，逗号后为共同限制。"
     scopeNote := "两种句法假设均待核，不把个案评价固化为法定解释。"
     externalFacts := ["同一行为的品行评价、是否侮辱学生及影响是否恶劣。"] },
   fun both c => (if both then c.poorCharacter.and c.insult else
     c.poorCharacter.or c.insult).and c.adverseImpact⟩

@[legal_model] def readings : LegalModel (Bool → Interpretation.Candidate Conduct) :=
  ⟨{ source := misconduct.reading.source
     methods := [.literal]
     conclusion := "比较恶劣影响已核实的案件中两种读法的肯定范围。"
     scopeNote := "只作法学复核对照，两者均未获确认。" },
   fun both =>
     { id := if both then "both" else "either"
       provisionId := "cn_04_020:2009-08-27:37.1.3"
       methods := [.literal]
       basis := { kind := .statutoryText, sourceTitle := "教师法第37条第一款第三项"
                  scopeNote := if both then "共同描述一种情形" else "并列两类情形" }
       status := .unverified
       applies := fun c => c.adverseImpact = .established
       holds := fun c => misconduct.expected both c = .established }⟩

theorem impact_required (b : Bool) (p i : FactStatus) :
    misconduct.expected b ⟨p, i, .negated⟩ = .negated := by
  cases b <;> cases p <;> cases i <;> rfl

theorem reading_split (a b : FactStatus) :
    let c : Conduct := ⟨a, b, .established⟩
    (misconduct.expected true c = .negated ∧ misconduct.expected false c = .established) ↔
      (a = .established ∧ b = .negated) ∨ (a = .negated ∧ b = .established) := by
  cases a <;> cases b <;> decide

example : (readings.expected true).isCurrent = false ∧
    (readings.expected false).isCurrent = false := by decide

/-- 同一教师、同一事项。主体待核、范围外或证据自相矛盾时，不能据此给出处理结论。 -/
@[legal_model] structure Incident where
  teacher : FactStatus
  coherent : FactStatus
  intentionalFailure : FactStatus
  resultingLoss : FactStatus
  corporal : FactStatus
  persistsAfterEducation : FactStatus
  conduct : Conduct

/-- 第一款的三种事由。 -/
@[legal_model, legal_non_action] inductive Ground where
  | taskLoss
  | uncorrectedPunishment
  | adverseConduct
  deriving DecidableEq

@[legal_model] def listed : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1"⟩, "下列情形之一"⟩
     methods := [.literal]
     supporting := [⟨failure.reading.source, .relatedProvision, "第一项。"⟩,
       ⟨punishment.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨misconduct.reading.source, .relatedProvision, "第三项。"⟩]
     conclusion := "三项是并列事由。"
     scopeNote := "只列第一款范围。" },
   [.taskLoss, .uncorrectedPunishment, .adverseConduct]⟩

@[legal_model] def listedTerms : LegalModel.EnumerationMapping listed where
  entries := [("故意不完成教育教学任务给教育教学工作造成损失的", [.taskLoss]),
    ("体罚学生，经教育不改的", [.uncorrectedPunishment]),
    ("品行不良、侮辱学生，影响恶劣的", [.adverseConduct])]

@[legal_model] def referred : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "2"⟩, "前款第（二）项、第（三）项"⟩
     methods := [.literal]
     supporting := [⟨punishment.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨misconduct.reading.source, .relatedProvision, "第三项。"⟩]
     conclusion := "只转引后两项。"
     scopeNote := "仅指第二款转引范围。" },
   [.uncorrectedPunishment, .adverseConduct]⟩

@[legal_model] def referredTerms : LegalModel.EnumerationMapping referred where
  entries := [("前款第（二）项", [.uncorrectedPunishment]), ("第（三）项", [.adverseConduct])]

/-- 逐项核事实，主体和证据一致性在适用时另核。 -/
@[legal_model] def grounds : LegalModel (Bool → Incident → Ground → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1"⟩,
        "教师有下列情形之一的，由所在学校、其他教育机构或者教育行政部门给予行政处分或者解聘："⟩
     methods := [.literal]
     supporting := listed.reading.supporting
     conclusion := "各项只用本项所需事实，不能用第一项的损失代替第三项的影响。"
     scopeNote := "只查事由。"
     externalFacts := ["故意不完成与损失、体罚与经教育不改、品行与侮辱及影响。"] },
   fun both i g => match g with
   | .taskLoss => failure.expected i.intentionalFailure i.resultingLoss
   | .uncorrectedPunishment => punishment.expected i.corporal i.persistsAfterEducation
   | .adverseConduct => misconduct.expected both i.conduct⟩

@[legal_model] def discipline : LegalModel (Bool → Incident → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := grounds.reading.supporting
     conclusion := "任一项成立即具备行政处分或者解聘事由。"
     scopeNote := "不选定具体处理机关、措施或程序，不判断资格丧失。"
     assumptions := ["教师身份未确认或证据未经一致性核查时暂不适用。"]
     externalFacts := ["教师身份、同一事项的证据一致性及三项事实。"] },
   fun both i => if i.teacher.and i.coherent = .established then
     listed.expected.foldr (fun g acc => (grounds.expected both i g).or acc) .negated else .undetermined⟩

@[legal_model] def criminal : LegalModel (Bool → Incident → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "2"⟩,
        "教师有前款第（二）项、第（三）项所列情形之一，情节严重，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨punishment.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨misconduct.reading.source, .relatedProvision, "第三项。"⟩]
     conclusion := "第二或第三项成立，还须该事项情节严重且构成犯罪。"
     scopeNote := "只核第二款转引，不独立定罪，也不排除刑法另有依据。"
     assumptions := ["身份和证据一致性核查涵盖本次输入的全部事实。"]
     externalFacts := ["教师身份、事实一致性、第二及第三项事实、同一事项严重性和犯罪构成。"] },
   fun both i serious crime => if i.teacher.and i.coherent = .established then
     ((referred.expected.foldr (fun g acc => (grounds.expected both i g).or acc) .negated).and serious).and crime else .undetermined⟩

theorem discipline_iff (b : Bool) (i : Incident) :
    discipline.expected b i = .established ↔
      i.teacher = .established ∧ i.coherent = .established ∧
      ((i.intentionalFailure = .established ∧ i.resultingLoss = .established) ∨
       (i.corporal = .established ∧ i.persistsAfterEducation = .established) ∨
       misconduct.expected b i.conduct = .established) := by
  simp [discipline, listed, grounds, failure, punishment,
    apply_ite (fun x : FactStatus => x = .established), or_yes, FactStatus.and_eq_established_iff,
    and_assoc]

theorem criminal_iff (b : Bool) (i : Incident) (s c : FactStatus) :
    criminal.expected b i s c = .established ↔
      i.teacher = .established ∧ i.coherent = .established ∧
      ((i.corporal = .established ∧ i.persistsAfterEducation = .established) ∨
       misconduct.expected b i.conduct = .established) ∧ s = .established ∧ c = .established := by
  simp [criminal, referred, grounds, punishment,
    apply_ite (fun x : FactStatus => x = .established), or_yes, FactStatus.and_eq_established_iff, and_assoc]

theorem unresolved_scope (b : Bool) (i : Incident) (s c : FactStatus)
    (h : i.teacher ≠ .established ∨ i.coherent ≠ .established) :
    discipline.expected b i = .undetermined ∧ criminal.expected b i s c = .undetermined := by
  rcases h with h | h <;> simp [discipline, criminal, FactStatus.and_eq_established_iff, h]

theorem first_only (b : Bool) (s c : FactStatus) :
    let i : Incident := ⟨.established, .established, .established, .established,
      .negated, .negated, ⟨.negated, .negated, .negated⟩⟩
    discipline.expected b i = .established ∧ criminal.expected b i s c = .negated := by
  cases b <;> exact ⟨rfl, rfl⟩

theorem corporal_boundary (b : Bool) (p : FactStatus) :
    let i : Incident := ⟨.established, .established, .negated, .negated,
      .established, p, ⟨.negated, .negated, .negated⟩⟩
    discipline.expected b i = p ∧ criminal.expected b i .established .established = p := by
  cases b <;> cases p <;> exact ⟨rfl, rfl⟩

theorem reading_changes_referral (s c : FactStatus) :
    let i : Incident := ⟨.established, .established, .negated, .negated,
      .negated, .negated, ⟨.established, .negated, .established⟩⟩
    criminal.expected true i s c = .negated ∧ criminal.expected false i s c = s.and c := by
  cases s <;> cases c <;> exact ⟨rfl, rfl⟩

-- 核对按时获酬、学历分项与刑责转引等易错的条款位置。
example :
    [shortfall.reading, diplomas.reading, educated.reading, examRequired.reading,
     recognition.reading, averageFloor.reading, failure.reading, punishment.reading,
     misconduct.reading, listed.reading, grounds.reading, discipline.reading,
     referred.reading, criminal.reading, correction.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(7, "1.4"), (11, "1.5"), (11, "1.5"), (11, "2"), (13, "2"), (25, "1"),
     (37, "1.1"), (37, "1.2"), (37, "1.3"), (37, "1"), (37, "1"), (37, "1"),
     (37, "2"), (37, "2"), (38, "1")] := by decide

end CnLaw.Semantics.Teachers.RightsDuties

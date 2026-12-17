import CnLaw.Semantics.Administrative.PoliceRank.Adjustment

/-!
# 《中华人民共和国人民警察警衔条例》晋级、降级与离退休后的警衔
2009-08-27 修正施行。https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3509578.html
第14、15、17条区分期限、考核、选升和培训。第21条重新确定计期档次。
第19条第1款与第22条区分保留、佩带禁令和取消。限身份已核定的人民警察。
复用 Adjustment 的衔序和职务幅度。各项只判断本条效果，不作批准决定。
-/

namespace CnLaw.Semantics.Administrative.PoliceRank.Progression
open CnLaw CnLaw.Organization CnLaw.Semantics.Administrative.PoliceRank.Adjustment

/-- 两段的起衔、终衔和逐级年数。终衔是最后一步的到达点。 -/
@[legal_model] def periods : LegalModel (List (Rank × Rank × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_017", "2009-08-27"⟩ 14 "2"
       "二级警员至一级警司，每晋升一级为三年；一级警司至一级警督，每晋升一级为四年。"
     methods := [.literal]
     conclusion := "按一次晋升的起点分档，升到一级警司与从一级警司再升适用不同期限。"
     scopeNote := "仅第十四条定期晋级。" },
   [(.«二级警员», .«一级警司», 3), (.«一级警司», .«一级警督», 4)]⟩

@[legal_model] def periodTerms : LegalModel.EnumerationMapping periods :=
  { entries := [("二级警员至一级警司，每晋升一级为三年", [(.«二级警员», .«一级警司», 3)]),
                ("一级警司至一级警督，每晋升一级为四年", [(.«一级警司», .«一级警督», 4)])] }

/-- 按现衔查找下一步所需年数。无定期档次与年数尚未查明分开。 -/
@[legal_model] def years (r : Rank) : Option Nat :=
  (periods.expected.find? fun (lo, hi, _) =>
    decide (level lo ≤ level r ∧ level r < level hi)).map (fun x => x.2.2)

@[legal_model] def clockRule : LegalModel (Rank → Option Nat) :=
  ⟨{ source := periods.reading.source.atPosition 14 "1"
       "二级警督以下的人民警察，在其职务等级编制警衔幅度内，根据本条规定的期限和条件晋级。"
     supporting := [⟨periods.reading.source, .relatedProvision, "两段期限。"⟩]
     methods := [.systematic]
     conclusion := "以下含二级警督，一级警督不再有下一档定期年数。"
     scopeNote := "不判断职务幅度内是否还有上升空间。" }, years⟩

theorem years_by_rank (r : Rank) :
    (years r = some 3 ↔ r ∈ ([.«二级警员», .«一级警员», .«三级警司», .«二级警司»] : List Rank)) ∧
    (years r = some 4 ↔ r ∈ ([.«一级警司», .«三级警督», .«二级警督»] : List Rank)) ∧
    (years r = none ↔ level r ≥ level .«一级警督») := by
  cases r <;> decide

/-- 已核定计入的完整周年数，包括在职院校培训时间。不将年换算成固定天数。 -/
@[legal_model] def mature (r : Rank) (credited : Option Nat) : FactStatus :=
  match years r, credited with
  | some n, some y => .ofBool (decide (n ≤ y))
  | _, _ => .undetermined

@[legal_model] def maturity : LegalModel (Rank → Option Nat → FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 14 "2"
       "在职的人民警察在院校培训的时间，计算在警衔晋级的期限内。"
     supporting := [⟨periods.reading.source, .relatedProvision, "逐级期限。"⟩]
     methods := [.systematic]
     conclusion := "包含培训时间的计入年数达到本档年数即届满。"
     scopeNote := "无定期档次时不作到期判断。"
     externalFacts := ["起算及计入时间已合并核定，未核定用 none。"] }, mature⟩

theorem maturity_iff (r : Rank) (y : Option Nat) :
    (mature r y = .established ↔ ∃ n t, years r = some n ∧ y = some t ∧ n ≤ t) ∧
    (mature r y = .undetermined ↔ years r = none ∨ y = none) := by
  unfold mature
  cases years r <;> cases y <;> simp [FactStatus.ofBool] <;> split <;> simp_all

theorem anniversaries (r : Rank) (n : Nat) (h : years r = some n) :
    mature r (some 0) = .negated ∧ mature r (some (n - 1)) = .negated ∧
    mature r (some n) = .established ∧ mature r (some (n + 1)) = .established := by
  have hp : 0 < n := by
    have : years r = some 3 ∨ years r = some 4 ∨ years r = none := by cases r <;> decide
    rcases this with e | e | e <;> simp_all <;> omega
  simp [mature, h, Nat.not_le.mpr hp, show ¬ n ≤ n - 1 by omega, FactStatus.ofBool]

/-- 三项考核内容。每项内部的全部要求由考核核实。 -/
@[legal_model, legal_non_action] inductive Criterion where
  | compliance | competence | conduct
  deriving DecidableEq

@[legal_model] def criteria : LegalModel (List Criterion) :=
  ⟨{ source := periods.reading.source.atPosition 14 "3.1" "执行国家的法律、法规和政策，遵纪守法；"
     supporting := [
       ⟨periods.reading.source.atPosition 14 "3.2" "胜任本职工作；", .relatedProvision, "第二项。"⟩,
       ⟨periods.reading.source.atPosition 14 "3.3" "联系群众，廉洁奉公，作风正派。", .relatedProvision, "第三项。"⟩]
     methods := [.literal]
     conclusion := "三项并列，须全部具备。"
     scopeNote := "不为品行或胜任能力设分数。" },
   [.compliance, .competence, .conduct]⟩

@[legal_model] def criterionTerms : LegalModel.EnumerationMapping criteria :=
  { entries := [("执行国家的法律、法规和政策，遵纪守法", [.compliance]),
                ("胜任本职工作", [.competence]), ("联系群众，廉洁奉公，作风正派", [.conduct])] }

/-- 同一职务幅度内拟逐级晋升。依次返回应晋、应延期、可提前三种依据。 -/
@[legal_model] def regular (p : Post) (r t : Rank) (y : Option Nat)
    (assessment : Criterion → FactStatus) (merit : FactStatus) :
    FactStatus × FactStatus × FactStatus :=
  if !inBand p r || level r ≥ level .«一级警督» then
    (.undetermined, .undetermined, .undetermined)
  else if inBand p t && decide (level t = level r + 1) then
    let due := mature r y
    let qualified := FactStatus.all (criteria.expected.map assessment)
    (due.and qualified, due.and qualified.not, due.not.and merit)
  else (.negated, .negated, .negated)

@[legal_model] def regularRule : LegalModel (Post → Rank → Rank → Option Nat →
    (Criterion → FactStatus) → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 14 "4"
       "晋级期限届满，经考核具备晋级条件的，应当逐级晋升；不具备晋级条件的，应当延期晋升。在工作中有突出功绩的，可以提前晋升。"
     supporting := [⟨clockRule.reading.source, .relatedProvision, "职务范围。"⟩,
                    ⟨periods.reading.source, .relatedProvision, "届满标准。"⟩,
                    ⟨criteria.reading.source, .relatedProvision, "考核项见三项映射。"⟩]
     methods := [.literal, .systematic]
     conclusion := "逐级方案届满按考核分流，提前限未届满且有突出功绩，保留裁量。"
     scopeNote := "仅查这一步的依据。现衔超幅或属选升时待核，不处理职务变动或跨级方案的其他依据。"
     externalFacts := ["逐项考核结论，未考核填未定。工作中突出功绩另核。"] }, regular⟩

theorem due_routes (p : Post) (r t : Rank) (y : Option Nat)
    (a : Criterion → FactStatus) (m : FactStatus)
    (hr : inBand p r = true) (ht : inBand p t = true) (hs : level t = level r + 1)
    (hd : mature r y = .established) :
    ((regular p r t y a m).1 = .established ↔ ∀ c, a c = .established) ∧
    ((regular p r t y a m).2.1 = .established ↔ ∃ c, a c = .negated) ∧
    (regular p r t y a m).2.2 = .negated := by
  have hl : ¬ level r ≥ level .«一级警督» := by
    intro h
    simp [mature, (years_by_rank r).2.2.mpr h] at hd
  have ha : (∀ c, a c = .established) ↔
      a .compliance = .established ∧ a .competence = .established ∧ a .conduct = .established :=
    ⟨fun h => ⟨h _, h _, h _⟩, fun h c => by cases c <;> simp_all⟩
  have hn : (∃ c, a c = .negated) ↔
      a .compliance = .negated ∨ a .competence = .negated ∨ a .conduct = .negated := by
    constructor
    · rintro ⟨c,h⟩
      cases c <;> simp [h]
    · rintro (h|h|h)
      · exact ⟨.compliance,h⟩
      · exact ⟨.competence,h⟩
      · exact ⟨.conduct,h⟩
  simp only [regular, hr, ht, hl, hs, hd, ha, hn, criteria, List.map, FactStatus.all]
  cases a .compliance <;> cases a .competence <;> cases a .conduct <;> cases m <;> decide

theorem early_route (p : Post) (r t : Rank) (y : Option Nat)
    (a : Criterion → FactStatus) (m : FactStatus)
    (hr : inBand p r = true) (ht : inBand p t = true) (hs : level t = level r + 1)
    (hl : level r < level .«一级警督») :
    (regular p r t y a m).2.2 = .established ↔ mature r y = .negated ∧ m = .established := by
  simp [regular, hr, ht, hs, Nat.not_le.mpr hl, FactStatus.and_eq_established_iff]
  cases mature r y <;> cases m <;> decide

/-- 对象不符不作结论。对象相符时，越幅或非相邻目标不能走这一逐级路径。 -/
theorem regular_scope (p : Post) (r t : Rank) (y : Option Nat)
    (a : Criterion → FactStatus) (m : FactStatus) :
    ((inBand p r = false ∨ level .«一级警督» ≤ level r) →
      regular p r t y a m = (.undetermined,.undetermined,.undetermined)) ∧
    (inBand p r = true → level r < level .«一级警督» →
      (inBand p t = false ∨ level t ≠ level r + 1) →
      regular p r t y a m = (.negated,.negated,.negated)) := by
  simp [regular]
  constructor
  · intro h
    grind
  · intro hr hl h
    simp [hr, Nat.not_le.mpr hl]
    grind

/-- 两项选升依据均须纳入考量。 -/
@[legal_model, legal_non_action] inductive Basis where
  | characterAndAbility | performance
  deriving DecidableEq

@[legal_model] def bases : LegalModel (List Basis) :=
  ⟨{ source := periods.reading.source.atPosition 15 "1" "根据其德才表现和工作实绩实行选升。"
     methods := [.literal]
     conclusion := "和连接两项不同依据。"
     scopeNote := "不规定权重。" }, [.characterAndAbility, .performance]⟩

@[legal_model] def basisTerms : LegalModel.EnumerationMapping bases :=
  { entries := [("德才表现", [.characterAndAbility]), ("工作实绩", [.performance])] }

/-- 只查选升方案的衔级范围和是否依据两项材料，不评价优劣。 -/
@[legal_model] def selection : LegalModel (Post → Rank → Rank → (Basis → FactStatus) → FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 15 "1"
       "一级警督以上的人民警察的警衔晋级，在职务等级编制警衔幅度内，根据其德才表现和工作实绩实行选升。"
     methods := [.literal]
     conclusion := "以上含一级警督，拟升衔须更高且在幅度内，德才表现与工作实绩均须作为依据。"
     scopeNote := "现衔不在幅度内或不属选升对象时待核。不设年限或推定当选。"
     externalFacts := ["是否分别以德才表现、工作实绩为依据。"] },
   fun p r t evidence =>
     if !inBand p r || level r < level .«一级警督» then .undetermined
     else if inBand p t && decide (level r < level t) then FactStatus.all (bases.expected.map evidence)
     else .negated⟩

theorem selection_iff (p : Post) (r t : Rank) (a : Basis → FactStatus) :
    selection.expected p r t a = .established ↔
      inBand p r = true ∧ level .«一级警督» ≤ level r ∧ inBand p t = true ∧
      level r < level t ∧ a .characterAndAbility = .established ∧ a .performance = .established := by
  simp [selection, bases, FactStatus.all, FactStatus.and_established]
  (repeat' split) <;> simp_all [FactStatus.and_eq_established_iff] <;> grind

/-- 两个跨等方向，各以起等和目标等的最低、最高衔表示。 -/
@[legal_model] def crossings : LegalModel (List ((Rank × Rank) × (Rank × Rank))) :=
  ⟨{ source := periods.reading.source.atPosition 17 "1" "警司晋升警督，警督晋升警监"
     methods := [.literal, .systematic]
     conclusion := "按警衔等判断两个方向，不限每等中的某一级。"
     scopeNote := "沿用已核定衔序，不扩张到其他跨等组合。" },
   [((.«三级警司»,.«一级警司»),(.«三级警督»,.«一级警督»)),
    ((.«三级警督»,.«一级警督»),(.«三级警监»,.«一级警监»))]⟩

@[legal_model] def crossingTerms : LegalModel.EnumerationMapping crossings :=
  { entries := [("警司晋升警督", [((.«三级警司»,.«一级警司»),(.«三级警督»,.«一级警督»))]),
                ("警督晋升警监", [((.«三级警督»,.«一级警督»),(.«三级警监»,.«一级警监»))])] }

/-- 输出是否须先培训，以及是否仍有未满足的培训要求。 -/
@[legal_model] def training : LegalModel (Rank → Rank → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 17 "1"
       "警司晋升警督，警督晋升警监，经相应的人民警察院校培训合格后，方可晋升。"
     methods := [.literal]
     conclusion := "所列方向必须事先培训合格。其他晋升不据此设障。"
     scopeNote := "非升衔输入待核。培训通过不代表准予晋升。"
     externalFacts := ["晋升前是否已经相应人民警察院校培训合格。"] },
   fun r t passed =>
     if level t ≤ level r then (.undetermined, .undetermined)
     else if crossings.expected.any (fun ((a,b),(c,d)) =>
       decide (level a ≤ level r ∧ level r ≤ level b ∧ level c ≤ level t ∧ level t ≤ level d))
     then (.established, passed.not) else (.negated, .negated)⟩

theorem training_scope (r t : Rank) (f : FactStatus) :
    (training.expected r t f).1 = .established ↔
      (3 ≤ level r ∧ level r ≤ 5 ∧ 6 ≤ level t ∧ level t ≤ 8) ∨
      (6 ≤ level r ∧ level r ≤ 8 ∧ 9 ≤ level t ∧ level t ≤ 11) := by
  cases r <;> cases t <;> cases f <;> decide

theorem nonrise_pending (r t : Rank) (f : FactStatus) (h : level t ≤ level r) :
    training.expected r t f = (.undetermined,.undetermined) := by
  simp [training, h]

/-- 同一跨等晋升既可能到期应晋，又必须等培训合格。 -/
theorem due_but_training (f : FactStatus) (m : FactStatus) :
    (regular .«科员» .«一级警司» .«三级警督» (some 4) (fun _ => .established) m).1 = .established ∧
    (training.expected .«一级警司» .«三级警督» f).2 = f.not ∧
    (training.expected .«一级警督» .«三级警监» f).2 = f.not := by
  cases f <;> cases m <;> decide

example (a : Criterion → FactStatus) (m : FactStatus) :
    regular .«办事员» .«一级警司» .«三级警督» (some 4) a m = (.negated,.negated,.negated) := by rfl

/-- 降级的裁量依据，不把违纪直接等同于已经受处分。 -/
@[legal_model] def mayReduce : LegalModel (Rank → FactStatus → FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 21 "1" "人民警察违犯警纪的，可以给予警衔降级的处分。"
     supporting := [⟨periods.reading.source.atPosition 21 "2" "人民警察警衔降级不适用于二级警员。",
                     .relatedProvision, "最低衔排除。"⟩]
     methods := [.systematic]
     conclusion := "二级警员一律排除，其他衔级需核实违犯警纪。"
     scopeNote := "不代行裁量或确定降几级。" },
   fun r breach => if r = .«二级警员» then .negated else breach⟩

theorem reduction_iff (r : Rank) (b : FactStatus) :
    (mayReduce.expected r b = .established ↔ r ≠ .«二级警员» ∧ b = .established) ∧
    (mayReduce.expected r b = .undetermined ↔ r ≠ .«二级警员» ∧ b = .undetermined) := by
  cases r <;> cases b <;> decide

/-- 实际降级后，只计新衔期间。旧衔、降后衔与违纪依据不相容时不确认到期。 -/
@[legal_model] def restarted : LegalModel (Rank → Rank → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 21 "1"
       "人民警察受警衔降级处分后，其警衔晋级的期限按照降级后的警衔等级重新计算。"
     supporting := [⟨periods.reading.source, .relatedProvision, "新衔对应的逐级期限。"⟩,
                    ⟨mayReduce.reading.source, .relatedProvision, "降级依据。"⟩]
     methods := [.systematic]
     conclusion := "实际受处分并降低衔级后，按新衔重新计期，不结转旧衔年数。"
     scopeNote := "只查期限，降后仍属选升者无定期结论。"
     externalFacts := ["已受警衔降级处分，原衔、降后衔、违纪事实和降后计入的完整周年数。"] },
   fun old new breach elapsed =>
     if mayReduce.expected old breach = .established ∧ level new < level old
     then mature new elapsed else .undetermined⟩

theorem restart_pending (r s : Rank) (b : FactStatus) (y : Option Nat) :
    restarted.expected r s b y = .undetermined ↔
      r = .«二级警员» ∨ b ≠ .established ∨ level r ≤ level s ∨ years s = none ∨ y = none := by
  simp only [restarted, (reduction_iff r b).1]
  split <;> simp_all [(maturity_iff s y).2] <;> grind

theorem shorter_after_reduction (y : Nat) :
    restarted.expected .«一级警司» .«二级警司» .established (some y) = .established ↔ 3 ≤ y := by
  change FactStatus.ofBool (decide (3 ≤ y)) = .established ↔ _
  simp [FactStatus.ofBool]
  split <;> simp_all

/-- 刑事取消事由。每项都指犯罪后被依法判处相应刑罚的完整事实。 -/
@[legal_model, legal_non_action] inductive Sentence where
  | lossOfPoliticalRights | fixedTermOrHigher
  deriving DecidableEq

@[legal_model] def sentences : LegalModel (List Sentence) :=
  ⟨{ source := periods.reading.source.atPosition 22 "2" "剥夺政治权利或者有期徒刑以上刑罚"
     methods := [.literal]
     conclusion := "两项为可并存的选择条件，以上包括有期徒刑本身。"
     scopeNote := "不以被调查、起诉代替依法判处。" },
   [.lossOfPoliticalRights, .fixedTermOrHigher]⟩

@[legal_model] def sentenceTerms : LegalModel.EnumerationMapping sentences :=
  { entries := [("剥夺政治权利", [.lossOfPoliticalRights]), ("有期徒刑以上刑罚", [.fixedTermOrHigher])] }

@[legal_model] def criminal : LegalModel ((Sentence → FactStatus) → FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 22 "2"
       "人民警察犯罪，被依法判处剥夺政治权利或者有期徒刑以上刑罚的，其警衔相应取消。"
     methods := [.literal]
     conclusion := "任一刑事事由成立即取消。"
     scopeNote := "仅判断第二款，不处理开除。"
     externalFacts := ["逐项核定犯罪及依法判刑事实，无法核实的项为未定。"] },
   fun facts => sentences.expected.foldr (fun s acc => (facts s).or acc) .negated⟩

@[legal_model] def cancellation : LegalModel (FactStatus → (Sentence → FactStatus) → FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 22 "1" "人民警察被开除公职的，其警衔相应取消。"
     supporting := [⟨criminal.reading.source, .relatedProvision, "独立的刑事事由。"⟩]
     methods := [.systematic]
     conclusion := "开除公职独立触发取消，无须同时判刑。"
     scopeNote := "限在职时的取消事由，不从辞退推定开除。" },
   fun expelled facts => expelled.or (criminal.expected facts)⟩

theorem cancellation_iff (e : FactStatus) (a : Sentence → FactStatus) :
    (cancellation.expected e a = .established ↔ e = .established ∨
      a .lossOfPoliticalRights = .established ∨ a .fixedTermOrHigher = .established) ∧
    (cancellation.expected e a = .negated ↔ e = .negated ∧
      a .lossOfPoliticalRights = .negated ∧ a .fixedTermOrHigher = .negated) := by
  simp only [cancellation, criminal, sentences, List.foldr]
  cases e <;> cases a .lossOfPoliticalRights <;> cases a .fixedTermOrHigher <;> decide

/-- 两类已核定离退休身份。 -/
@[legal_model, legal_non_action] inductive Retirement where
  | veteran | ordinary
  deriving DecidableEq

@[legal_model] def retirees : LegalModel (List Retirement) :=
  ⟨{ source := periods.reading.source.atPosition 19 "1" "人民警察离休、退休的"
     methods := [.literal]
     conclusion := "离休、退休同受第一款调整。"
     scopeNote := "不处理第二款的离岗情形。" }, [.veteran, .ordinary]⟩

@[legal_model] def retirementTerms : LegalModel.EnumerationMapping retirees :=
  { entries := [("离休", [.veteran]), ("退休", [.ordinary])] }

/-- 离退休时有衔，随后核查刑事取消。依次返回仍保留、不得佩带。 -/
@[legal_model] def retained : LegalModel (Retirement → (Sentence → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := periods.reading.source.atPosition 19 "1" "人民警察离休、退休的，其警衔予以保留，但不得佩带标志。"
     supporting := [
       ⟨periods.reading.source.atPosition 22 "3" "离休、退休的人民警察犯罪的，适用前款的规定。",
         .relatedProvision, "将刑事取消规则适用于两类离退休人员。"⟩,
       ⟨criminal.reading.source, .relatedProvision, "转引的刑罚门槛。"⟩]
     methods := [.systematic]
     conclusion := "离退休保留受后续刑事取消限制，保留不解除佩带禁令。"
     scopeNote := "只查离退休时有衔者，未推断其他取消事由。"
     externalFacts := ["离退休身份与离退休后各项刑事事由。"] },
   fun kind facts =>
     let covered := FactStatus.ofBool (retirees.expected.contains kind)
     (covered.and (criminal.expected facts).not, covered)⟩

theorem retirement_effect (k : Retirement) (a : Sentence → FactStatus) :
    (retained.expected k a).2 = .established ∧
    ((retained.expected k a).1 = .established ↔
      a .lossOfPoliticalRights = .negated ∧ a .fixedTermOrHigher = .negated) ∧
    ((retained.expected k a).1 = .negated ↔
      a .lossOfPoliticalRights = .established ∨ a .fixedTermOrHigher = .established) := by
  simp only [retained, criminal, sentences, List.foldr]
  cases k <;> cases a .lossOfPoliticalRights <;> cases a .fixedTermOrHigher <;> decide

theorem pending_sentence (k : Retirement) (a : Sentence → FactStatus)
    (h : a .lossOfPoliticalRights = .negated) (u : a .fixedTermOrHigher = .undetermined) :
    retained.expected k a = (.undetermined, .established) := by
  simp only [retained, criminal, sentences, List.foldr, h, u]
  cases k <;> decide

-- 对照全国目录逐款核对主法源，防止只改定位而保留原计算。
example :
    [periods.reading.source, clockRule.reading.source, maturity.reading.source,
     criteria.reading.source, regularRule.reading.source, bases.reading.source,
     selection.reading.source, crossings.reading.source, training.reading.source,
     mayReduce.reading.source, restarted.reading.source, sentences.reading.source,
     criminal.reading.source, cancellation.reading.source, retirees.reading.source,
     retained.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(14,"2"), (14,"1"), (14,"2"), (14,"3.1"), (14,"4"), (15,"1"), (15,"1"),
     (17,"1"), (17,"1"), (21,"1"), (21,"1"), (22,"2"), (22,"2"), (22,"1"),
     (19,"1"), (19,"1")] := by decide

end CnLaw.Semantics.Administrative.PoliceRank.Progression

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国刑事诉讼法》强制措施期限与会见手续
2018-10-26 修正施行。第39、79、91、119、156、158、159条。
https://wb.flk.npc.gov.cn/flfg/PDF/da00605597e54c3099cf628755a26e67.pdf

每次核验同一案件的一个阶段。先核定主体、对象、起算及计入期间，再比较上限。
日、自然月按覆盖实际期间所需的最少整单位数输入，零表示尚无计入时间。
未知期间传 none。按月不折日，不从日期推算届满日。各项合限均不证明措施整体合法。
-/

namespace CnLaw.Semantics.CriminalProcedure.CustodyLimits
open CnLaw CnLaw.Organization FactStatus

/-- 在已知属于两类案件之一的侦查期间，分别查会见许可和事先通知的缺失。 -/
@[legal_model] def missingSteps : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 39, "3"⟩,
        "危害国家安全犯罪、恐怖活动犯罪案件，在侦查期间辩护律师会见在押的犯罪嫌疑人，应当经侦查机关许可。上述案件，侦查机关应当事先通知看守所。"⟩
     methods := [.literal]
     conclusion := "许可与事先通知各有要求，任何一项均不能代替另一项。"
     scopeNote := "限本款两类案件侦查期间辩护律师会见在押犯罪嫌疑人，不判断会见效力。"
     externalFacts := ["侦查机关已许可、已事先通知看守所。"] },
   fun permit warned => (permit.not, warned.not)⟩

theorem notice_independent (s : FactStatus) :
    missingSteps.expected .established s = (.negated, s.not) ∧
    missingSteps.expected s .established = (s.not, .negated) := by
  exact ⟨rfl, rfl⟩

@[legal_auxiliary "统一比较可缺失的自然数与闭上界，不指定单位或法律期限"]
def withinLimit (cap : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => ofBool (decide (n ≤ cap))

@[legal_auxiliary "整数闭上界比较的充要条件"]
private theorem within_spec (k n : Nat) :
    withinLimit k (some n) = .established ↔ n ≤ k := by
  by_cases h : n ≤ k <;> simp [withinLimit, ofBool, h]

/-- 一次输入同一段时长，分别给出假设为取保候审、监视居住时的结果。 -/
@[legal_model] def measureLimits : LegalModel (Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 79, "1"⟩,
        "人民法院、人民检察院和公安机关对犯罪嫌疑人、被告人取保候审最长不得超过十二个月，监视居住最长不得超过六个月。"⟩
     methods := [.literal]
     conclusion := "最长不得超过包含本数，两种措施各用自己的自然月上限。"
     scopeNote := "仅限本款机关对犯罪嫌疑人、被告人的单次期间，不累加跨阶段期间。"
     externalFacts := ["计入的自然月数。"] },
   fun m => (withinLimit 12 m, withinLimit 6 m)⟩

theorem measure_limits_iff (m : Nat) :
    ((measureLimits.expected (some m)).1 = .established ↔ m ≤ 12) ∧
    ((measureLimits.expected (some m)).2 = .established ↔ m ≤ 6) :=
  ⟨within_spec _ _, within_spec _ _⟩

@[legal_model] def releaseDue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 79, "2"⟩,
        "对于发现不应当追究刑事责任或者取保候审、监视居住期限届满的，应当及时解除取保候审、监视居住。"⟩
     methods := [.literal]
     conclusion := "两项事由任一成立即应及时解除，届满不要求已经超期。"
     scopeNote := "限仍在执行的相应措施，不为及时设定固定天数。"
     externalFacts := ["发现不应追责、该措施实际期限届满。"] },
   fun noLiability expired => noLiability.or expired⟩

theorem expiry_suffices (s : FactStatus) :
    releaseDue.expected s .established = .established ∧
    releaseDue.expected .established s = .established ∧
    releaseDue.expected .negated s = s := by
  cases s <;> decide

/-- 先核两组条件，再以秒比较。只有两档结论不同才需要知道例外能否适用。 -/
@[legal_model] def summons :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 119, "2"⟩,
        "传唤、拘传持续的时间不得超过十二小时；案情特别重大、复杂，需要采取拘留、逮捕措施的，传唤、拘传持续的时间不得超过二十四小时。"⟩
     methods := [.literal]
     conclusion := "适用较长上限须同时满足案情条件与措施必要性，两个上限均含本数。"
     scopeNote := "仅查单次持续时间，不消除连续传唤、拘传变相拘禁的禁止。"
     externalFacts := ["案情特别重大、复杂这一整体评价、需要拘留或逮捕、计入秒数。"] },
   fun gravity need seconds =>
     (withinLimit (12 * 3600) seconds).or
       ((gravity.and need).and (withinLimit (24 * 3600) seconds))⟩

theorem summons_bands (g n : FactStatus) (s : Nat) :
    summons.expected g n (some s) =
      if s ≤ 43200 then .established else if s ≤ 86400 then g.and n else .negated := by
  by_cases h : s ≤ 43200
  · simp [summons, withinLimit, ofBool, h, FactStatus.or]
  · by_cases k : s ≤ 86400 <;> cases g <;> cases n <;>
      simp [summons, withinLimit, ofBool, h, k, FactStatus.and, FactStatus.or]

theorem summons_unknown (g n : FactStatus) :
    summons.expected g n none = .undetermined := by
  cases g <;> cases n <;> decide

/-- 公安机关认为被拘留人需要逮捕。分别核通常期限与实际采用的特殊延长。
增量缺证不影响通常期限的独立比较。 -/
@[legal_model] def submission :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 91, "1"⟩,
        "公安机关对被拘留的人，认为需要逮捕的，应当在拘留后的三日以内，提请人民检察院审查批准。在特殊情况下，提请审查批准的时间可以延长一日至四日。"⟩
     methods := [.literal]
     conclusion := "通常三日，特殊延长按实际增加的一至四日计算。"
     scopeNote := "第二项只查所主张的特殊延长路径，不认定已获延长。"
     externalFacts := ["特殊情况、延长日数、拘留后至提请的计入日数。"] },
   fun special extra days =>
     (withinLimit 3 days, match extra with
       | none => .undetermined
       | some e => special.and ((ofBool (decide (1 ≤ e ∧ e ≤ 4))).and
           (withinLimit (3 + e) days)))⟩

theorem submission_iff (s : FactStatus) (e d : Nat) :
    ((submission.expected s (some e) (some d)).1 = .established ↔ d ≤ 3) ∧
    ((submission.expected s (some e) (some d)).2 = .established ↔
      s = .established ∧ (1 ≤ e ∧ e ≤ 4) ∧ d ≤ 3 + e) := by
  by_cases h : 1 ≤ e <;> by_cases k : e ≤ 4 <;>
    simp [submission, and_eq_established_iff, within_spec, ofBool, h, k]

theorem no_increment_evidence (s : FactStatus) (d : Option Nat) :
    submission.expected s none d = (withinLimit 3 d, .undetermined) := rfl

@[legal_model, legal_non_action] inductive Pattern where
  | itinerant | repeated | joint
  deriving DecidableEq, Repr

@[legal_model] def patterns : LegalModel (List Pattern) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 91, "2"⟩,
        "流窜作案、多次作案、结伙作案"⟩
     methods := [.literal]
     conclusion := "三种作案情形可分别成立。"
     scopeNote := "仅列作案情形，另核重大嫌疑。" },
   [.itinerant, .repeated, .joint]⟩

@[legal_model] def patternTerms : LegalModel.EnumerationMapping patterns where
  entries := [("流窜作案", [.itinerant]), ("多次作案", [.repeated]), ("结伙作案", [.joint])]

@[legal_model] def extendedSubmission :
    LegalModel (FactStatus → (Pattern → FactStatus) → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 91, "2"⟩,
        "对于流窜作案、多次作案、结伙作案的重大嫌疑分子，提请审查批准的时间可以延长至三十日。"⟩
     methods := [.literal]
     conclusion := "重大嫌疑与至少一种作案情形并存时，可以延长至总共三十日。"
     scopeNote := "只检验适用该档的条件与最长期限，不推定实际延长或叠加第一款增量。"
     externalFacts := ["重大嫌疑、三种作案情形、拘留后至提请的计入日数。"] },
   fun major p d => major.and ((patterns.expected.foldr (fun x a => (p x).or a) .negated).and
     (withinLimit 30 d))⟩

@[legal_auxiliary "三值析取的确定成立条件"]
private theorem disjunction (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem extended_iff (m : FactStatus) (p : Pattern → FactStatus) (d : Nat) :
    extendedSubmission.expected m p (some d) = .established ↔
    m = .established ∧ (p .itinerant = .established ∨ p .repeated = .established ∨
      p .joint = .established) ∧ d ≤ 30 := by
  simp [extendedSubmission, patterns, and_eq_established_iff, disjunction, within_spec]

@[legal_model] def review : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 91, "3"⟩,
        "人民检察院应当自接到公安机关提请批准逮捕书后的七日以内，作出批准逮捕或者不批准逮捕的决定。"⟩
     methods := [.literal]
     conclusion := "检察院收书后七日内作决定，包含第七日。"
     scopeNote := "仅核作决定的时间，不判断是否应批准。"
     externalFacts := ["自收书后至决定的计入日数。"] },
   withinLimit 7⟩

theorem separate_clocks (s : FactStatus) (e : Option Nat) (d r : Nat) :
    ((submission.expected s e (some d)).1 = .established ∧
      review.expected (some r) = .established) ↔ d ≤ 3 ∧ r ≤ 7 :=
  and_congr (within_spec _ _) (within_spec _ _)

example : (submission.expected .negated none (some 2)).1 = .established ∧
    review.expected (some 8) = .negated := by decide

/-- 第156条分别查基础期间、延长条件及所用延长段是否同时合限。 -/
@[legal_model] def initial :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 156, "1"⟩,
        "对犯罪嫌疑人逮捕后的侦查羁押期限不得超过二个月。案情复杂、期限届满不能终结的案件，可以经上一级人民检察院批准延长一个月。"⟩
     methods := [.literal]
     conclusion := "基础二个月。案情复杂且期满不能终结，经上一级检察院批准可延长一个月。"
     scopeNote := "分别审查两段，不用延长追认基础段超期。"
     externalFacts := ["案情复杂、基础期满不能终结、上一级检察院批准、基础段和延长段各自计入月数。"] },
   fun complex unfinished higher base extra =>
     let ok := (complex.and unfinished).and higher
     (withinLimit 2 base, ok, ok.and (withinLimit 1 extra))⟩

theorem initial_iff (c u h : FactStatus) (b e : Nat) :
    ((initial.expected c u h (some b) (some e)).1 = .established ↔ b ≤ 2) ∧
    ((initial.expected c u h (some b) (some e)).2.2 = .established ↔
      ((c = .established ∧ u = .established) ∧ h = .established) ∧ e ≤ 1) := by
  simp [initial, and_eq_established_iff, within_spec]

/-- 每一项表示完整案件类型，事实可重合。 -/
@[legal_model, legal_non_action] inductive CaseKind where
  | remote | group | itinerant | extensive
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List CaseKind) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 158, "1.1"⟩,
        "交通十分不便的边远地区的重大复杂案件"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_09_001", "2018-10-26", 158, "1.2"⟩,
        "重大的犯罪集团案件"⟩, .relatedProvision, "第二项。"⟩,
       ⟨⟨⟨.registered "cn_09_001", "2018-10-26", 158, "1.3"⟩,
        "流窜作案的重大复杂案件"⟩, .relatedProvision, "第三项。"⟩,
       ⟨⟨⟨.registered "cn_09_001", "2018-10-26", 158, "1.4"⟩,
        "犯罪涉及面广，取证困难的重大复杂案件"⟩, .relatedProvision, "第四项。"⟩]
     conclusion := "任一完整类型即可满足案件范围要求，第二项不另加复杂条件。"
     scopeNote := "只列案件类型，不能仅凭流窜作案推定第三项成立。" },
   [.remote, .group, .itinerant, .extensive]⟩

@[legal_model] def kindTerms : LegalModel.EnumerationMapping kinds where
  entries := [("交通十分不便的边远地区的重大复杂案件", [.remote]),
    ("重大的犯罪集团案件", [.group]), ("流窜作案的重大复杂案件", [.itinerant]),
    ("犯罪涉及面广，取证困难的重大复杂案件", [.extensive])]

/-- 第158条与第159条分别传入本轮的省级检察院行为。 -/
@[legal_model] structure ProvincialStep where
  unfinishedAtExpiry : FactStatus
  approved : FactStatus
  decided : FactStatus

@[legal_model] def provincial :
    LegalModel ((CaseKind → FactStatus) → ProvincialStep → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 158, "1"⟩,
        "下列案件在本法第一百五十六条规定的期限届满不能侦查终结的，经省、自治区、直辖市人民检察院批准或者决定，可以延长二个月："⟩
     methods := [.literal]
     supporting := [⟨initial.reading.source, .relatedProvision, "核定前段期限。"⟩]
     conclusion := "四类之一且前段届满不能侦查终结，省级检察院批准或决定后可延长二个月。"
     scopeNote := "先输出条件，再核延长段。前段届满由外部按第156条实际适用期限核定。"
     externalFacts := ["各项归属、第156条期满不能终结、本轮省级检察院批准或决定、延长段月数。"] },
   fun facts step months =>
     let listed := kinds.expected.foldr (fun k a => (facts k).or a) .negated
     let ok := listed.and (step.unfinishedAtExpiry.and (step.approved.or step.decided))
     (ok, ok.and (withinLimit 2 months))⟩

theorem provincial_iff (f : CaseKind → FactStatus) (s : ProvincialStep) (m : Nat) :
    (provincial.expected f s (some m)).2 = .established ↔
    ((f .remote = .established ∨ f .group = .established ∨
      f .itinerant = .established ∨ f .extensive = .established) ∧
      s.unfinishedAtExpiry = .established ∧
      (s.approved = .established ∨ s.decided = .established)) ∧ m ≤ 2 := by
  simp [provincial, kinds, and_eq_established_iff, disjunction, within_spec]

/-- 有期徒刑的可能刑期按月比较，另查有无可能判处更重刑种。 -/
@[legal_model] def seriousPenalty : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 159, "1"⟩,
        "对犯罪嫌疑人可能判处十年有期徒刑以上刑罚"⟩
     methods := [.literal]
     conclusion := "以上含本数，有期徒刑十年合一百二十个月，更重刑种也满足。"
     scopeNote := "只核刑罚条件，不预测量刑。无可能判处有期徒刑用零，尚未核清用空值。"
     externalFacts := ["核定可能判处的最高有期徒刑月数、是否可能判处更重刑种。"] },
   fun term higher => higher.or (match term with
     | none => .undetermined
     | some months => ofBool (decide (120 ≤ months)))⟩

theorem ten_years (n : Nat) (h : FactStatus) :
    (seriousPenalty.expected (some n) h = .established ↔
      h = .established ∨ 120 ≤ n) ∧
    seriousPenalty.expected none h = h.or .undetermined := by
  by_cases k : 120 ≤ n <;> simp [seriousPenalty, disjunction, ofBool, k]

/-- 第159条独立核实前次依法延长并届满。刑罚输入为法定门槛的事实评价，含更重刑种。 -/
@[legal_model] def further :
    LegalModel (FactStatus → FactStatus → ProvincialStep → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_001", "2018-10-26", 159, "1"⟩,
        "对犯罪嫌疑人可能判处十年有期徒刑以上刑罚，依照本法第一百五十八条规定延长期限届满，仍不能侦查终结的，经省、自治区、直辖市人民检察院批准或者决定，可以再延长二个月。"⟩
     methods := [.literal]
     supporting := [⟨seriousPenalty.reading.source, .relatedProvision, "刑罚门槛。"⟩,
       ⟨provincial.reading.source, .relatedProvision, "须有前次实际延长并届满。"⟩]
     conclusion := "可能判处十年有期徒刑即达门槛，仍须前次延长期满不能终结和本次省级批准或决定。"
     scopeNote := "第一项为再延长条件，第二项合并再延长段时长，不从有资格延长推定已经延长。"
     externalFacts := ["可能判处十年有期徒刑以上刑罚、依法按第158条延长且期满、届满仍不能终结、本轮省级批准或决定、再延长月数。"] },
   fun severity prior step months =>
     let ok := (severity.and prior).and
       (step.unfinishedAtExpiry.and (step.approved.or step.decided))
     (ok, ok.and (withinLimit 2 months))⟩

theorem further_iff (t p : FactStatus) (s : ProvincialStep) (m : Nat) :
    (further.expected t p s (some m)).2 = .established ↔
    ((t = .established ∧ p = .established) ∧ s.unfinishedAtExpiry = .established ∧
      (s.approved = .established ∨ s.decided = .established)) ∧ m ≤ 2 := by
  simp [further, and_eq_established_iff, disjunction, within_spec]

theorem final_stage_threshold (n m : Nat) :
    (further.expected (seriousPenalty.expected (some n) .negated) .established
      ⟨.established, .negated, .established⟩ (some m)).2 = .established ↔
      120 ≤ n ∧ m ≤ 2 := by
  rw [further_iff, (ten_years n .negated).1]
  simp

theorem no_substitution (m : Option Nat) (s : ProvincialStep) :
    (further.expected .established .negated s m).1 = .negated ∧
    (further.expected .established .undetermined
      ⟨.established, .established, .negated⟩ m).1 = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 期间缺证时无法确定合限。已知其他要件不成立时，合取仍可被否定。 -/
theorem missing_periods (c u h : FactStatus) (f : CaseKind → FactStatus)
    (s : ProvincialStep) (p : Pattern → FactStatus) (e : Option Nat) :
    measureLimits.expected none = (.undetermined, .undetermined) ∧
    review.expected none = .undetermined ∧
    (submission.expected c e none).1 = .undetermined ∧
    (submission.expected c e none).2 ≠ .established ∧
    extendedSubmission.expected c p none ≠ .established ∧
    (initial.expected c u h none none).1 = .undetermined ∧
    (initial.expected c u h none none).2.2 ≠ .established ∧
    (provincial.expected f s none).2 ≠ .established ∧
    (further.expected c u s none).2 ≠ .established := by
  cases e <;> simp [measureLimits, review, submission, extendedSubmission, initial, provincial,
    further, withinLimit, and_eq_established_iff]

-- 防止同一期间数值仍可计算，却误引相邻条文。
example :
    [missingSteps.reading.source.provision,
     measureLimits.reading.source.provision,
     releaseDue.reading.source.provision,
     summons.reading.source.provision,
     submission.reading.source.provision,
     patterns.reading.source.provision,
     extendedSubmission.reading.source.provision,
     review.reading.source.provision,
     initial.reading.source.provision,
     kinds.reading.source.provision,
     provincial.reading.source.provision,
     seriousPenalty.reading.source.provision,
     further.reading.source.provision].map (fun p => (p.article, p.paragraph)) =
      [(39, "3"), (79, "1"), (79, "2"), (119, "2"), (91, "1"), (91, "2"),
       (91, "2"), (91, "3"), (156, "1"), (158, "1.1"), (158, "1"), (159, "1"),
       (159, "1")] := by decide

example :
    kinds.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(158, "1.2"), (158, "1.3"), (158, "1.4")] := by decide

end CnLaw.Semantics.CriminalProcedure.CustodyLimits

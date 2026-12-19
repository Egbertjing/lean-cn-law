import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Social.LaborInspection.Investigation
import CnLaw.Semantics.Social.LaborInspection.Period

/-!
《劳动保障监察条例》第17、20条（国务院令第423号，2004-11-01公布，2004-12-01施行）。
https://xzfg.moj.gov.cn/mobile/law/detail?LawID=128

对同案已完成的调查作回顾核查。查处期限以指定核查日及截至当日的渠道证据为准，
调查耗时由外部从立案日起核算。即使查处受阻，仍可检查实际发生的调查用了多久。
-/
namespace CnLaw.Semantics.LaborInspectionJointReview

open Std.Time CnLaw.Organization LaborInspectionPeriod LaborInspectionInvestigation

/-- 依次输入计入工作日数、情况复杂、部门负责人批准、实际延长30个工作日。
返回值表示“调查按期完成”的证据状态。 -/
@[legal_model] def completion :
    LegalModel (Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "labor_inspection_regulation_article_17", "2004-11-01", 17, "1"⟩,
       "劳动保障行政部门对违反劳动保障法律、法规或者规章的行为的调查，应当自立案之日起60个工作日内完成；对情况复杂的，经劳动保障行政部门负责人批准，可以延长30个工作日。"⟩
     methods := [.literal]
     conclusion := "基本期限内按期，超过最长期间则超期。其间须核实复杂性、负责人批准及实际延期。"
     scopeNote := "仅核查已完成调查的期限。可以延长不代表必然延长。"
     externalFacts := ["从立案到调查完成的计入工作日数", "复杂性、批准主体及批准事实、实际延期事实"] },
   fun days complex approved extended =>
     if timely days ⟨false, false, false⟩ then .established
     else if timely days ⟨true, true, true⟩ then complex.and (approved.and extended)
     else .negated⟩

/-- 同案保留两个结果，避免把发现日当作立案日，或用调查按期推定查处未受阻。 -/
@[legal_model] def review :
    LegalModel (Conduct → PlainDate → History → Nat → FactStatus → FactStatus →
      FactStatus → Result × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "labor_inspection_regulation_article_20", "2004-11-01", 20, "1"⟩,
       "违反劳动保障法律、法规或者规章的行为在2年内未被劳动保障行政部门发现，也未被举报、投诉的，劳动保障行政部门不再查处。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "labor_inspection_regulation_article_20", "2004-11-01", 20, "2"⟩,
         "前款规定的期限，自违反劳动保障法律、法规或者规章的行为发生之日起计算；违反劳动保障法律、法规或者规章的行为有连续或者继续状态的，自行为终了之日起计算。"⟩,
        .relatedProvision, "确定查处期限起算日。"⟩,
       ⟨completion.reading.source, .relatedProvision, "立案后的调查另计工作日。"⟩]
     conclusion := "分别报告两年查处期限是否阻却和调查是否按期完成，任一待核时保留另一项判断。"
     scopeNote := "不推导应否受理、处罚效力或工资请求权。"
     assumptions := ["沿用第20条模型，含公历两周年当日，无对应日取月末，未另作顺延。"]
     externalFacts := ["行为性质与日期、核查日、发现及举报投诉记录", "同案调查计入工作日和延期事实"] },
   fun conduct asOf history days c a e =>
     (assess conduct asOf history, completion.expected days c a e)⟩

theorem basic (d : Nat) (c a e : FactStatus) (h : d ≤ 60) :
    completion.expected d c a e = .established := by
  simp [completion, within_sixty d _ h]

theorem intermediate (d : Nat) (c a e : FactStatus) (lo : 60 < d) (hi : d ≤ 90) :
    completion.expected d c a e = c.and (a.and e) := by
  simp [completion, extension_window d _ lo hi]

theorem overrun (d : Nat) (c a e : FactStatus) (h : 90 < d) :
    completion.expected d c a e = .negated := by
  simp [completion, beyond_ninety d _ h]

theorem agrees_with_verified (d : Nat) (x : Extension) :
    completion.expected d (.ofBool x.complex) (.ofBool x.approved) (.ofBool x.extended) =
      FactStatus.ofBool (timely d x) := by
  by_cases h : d ≤ 60
  · rw [basic _ _ _ _ h, within_sixty _ _ h]; rfl
  by_cases k : d ≤ 90
  · rw [intermediate _ _ _ _ (by omega) k]
    have eq := extension_window d x (by omega) k
    rcases x with ⟨c, a, e⟩
    cases c <;> cases a <;> cases e <;> simp at eq <;> rw [eq] <;> rfl
  rw [overrun _ _ _ _ (by omega), beyond_ninety _ _ (by omega)]
  rfl

theorem pending_iff (d : Nat) (c a e : FactStatus) :
    completion.expected d c a e = .undetermined ↔
      60 < d ∧ d ≤ 90 ∧ c ≠ .negated ∧ a ≠ .negated ∧ e ≠ .negated ∧
        (c = .undetermined ∨ a = .undetermined ∨ e = .undetermined) := by
  by_cases h : d ≤ 60
  · simp [basic d c a e h, Nat.not_lt.mpr h]
  by_cases k : d ≤ 90
  · rw [intermediate _ _ _ _ (by omega) k]
    simp only [Nat.lt_of_not_ge h, k, true_and]
    cases c <;> cases a <;> cases e <;> decide
  simp [overrun d c a e (by omega), k]

theorem timely_event_overrun (conduct : Conduct) (asOf : PlainDate) (history : History)
    (occurred start : PlainDate) (d : Nat) (c a e : FactStatus)
    (s : startDates conduct = some (occurred, start))
    (valid : onOrBefore start asOf = true)
    (consistent : history.events.all (Evidence.consistent occurred asOf) = true)
    (event : history.events.any (Evidence.timely (lastDay start)) = true)
    (late : 90 < d) :
    review.expected conduct asOf history d c a e = (.notBarred, .negated) := by
  simp only [review, notBarred_of_timelyEvent _ _ _ _ _ s valid consistent event,
    overrun d c a e late]

theorem basic_review (conduct : Conduct) (asOf : PlainDate) (history : History)
    (d : Nat) (c a e : FactStatus) (h : d ≤ 60) (r : Result) :
    review.expected conduct asOf history d c a e = (r, .established) ↔
      assess conduct asOf history = r := by
  simp [review, basic d c a e h]

-- 同一核查日。闰日发生，平年二月末投诉，调查在第75个工作日完成。
example (approval : FactStatus) :
    review.expected (.oneOff (date("2020-02-29"))) (date("2023-08-01"))
      ⟨.confirmedAbsent, .confirmedAbsent, .firstOn (date("2022-02-28"))⟩
      75 .established approval .established = (.notBarred, approval) := by
  cases approval <;> decide

-- 晚一日首次投诉。即便调查在第60个工作日完成，也不消除查处阻却。
example : review.expected (.oneOff (date("2020-02-29"))) (date("2023-08-01"))
    ⟨.confirmedAbsent, .confirmedAbsent, .firstOn (date("2022-03-01"))⟩
    60 .undetermined .undetermined .undetermined = (.barred, .established) := by decide

-- 同日仅见投诉记录，不能排除先前投诉。已知不复杂足以否定延期。
example : review.expected (.oneOff (date("2020-02-29"))) (date("2023-08-01"))
    ⟨.confirmedAbsent, .confirmedAbsent, .observedOn (date("2022-03-01"))⟩
    61 .negated .undetermined .undetermined = (.needsReview, .negated) := by decide

-- 若行为至3月1日才终了，同一首次投诉仍在期内。
example : review.expected (.continuing (date("2020-02-29")) (some (date("2020-03-01"))))
    (date("2023-08-01")) ⟨.confirmedAbsent, .confirmedAbsent, .firstOn (date("2022-03-01"))⟩
    60 .undetermined .undetermined .undetermined = (.notBarred, .established) := by decide

example : review.expected (.oneOff (date("2020-02-29"))) (date("2023-08-01"))
    ⟨.unknown, .firstOn (date("2022-02-28")), .unknown⟩
    90 .established .established .established = (.notBarred, .established) := by decide

example : review.expected (.oneOff (date("2020-02-29"))) (date("2023-08-01"))
    ⟨.firstOn (date("2022-02-28")), .unknown, .unknown⟩
    91 .established .established .established = (.notBarred, .negated) := by decide

example : review.expected (.continuing (date("2020-02-29")) none) (date("2023-08-01"))
    ⟨.unknown, .unknown, .unknown⟩
    75 .established .established .negated = (.needsReview, .negated) := by decide

-- 核对主条款与辅助依据的顺序，避免将起算款、调查期限误挂到相邻条文。
example : completion.reading.source.provision = ⟨.registered "labor_inspection_regulation_article_17", "2004-11-01", 17, "1"⟩ ∧
    review.reading.source.provision = ⟨.registered "labor_inspection_regulation_article_20", "2004-11-01", 20, "1"⟩ ∧
    review.reading.supporting.map (·.source.provision) =
      [⟨.registered "labor_inspection_regulation_article_20", "2004-11-01", 20, "2"⟩, completion.reading.source.provision] := by
  decide

theorem review_limitation (x : Conduct) (t : PlainDate) (h : History) (d : Nat)
    (c a e : FactStatus) :
    (review.expected x t h d c a e).1 = assess x t h := rfl

theorem review_completion (x : Conduct) (t : PlainDate) (h : History) (d : Nat)
    (c a e : FactStatus) :
    (review.expected x t h d c a e).2 = completion.expected d c a e := rfl

theorem review_extension (x : Conduct) (t : PlainDate) (h : History) (d : Nat)
    (c a e : FactStatus) (lo : 60 < d) (hi : d ≤ 90) :
    review.expected x t h d c a e = (assess x t h, c.and (a.and e)) := by
  exact Prod.ext (review_limitation x t h d c a e)
    ((review_completion x t h d c a e).trans (intermediate d c a e lo hi))

example (approval : FactStatus) :
    review.expected (.oneOff (date("2020-02-29"))) (date("2023-08-01"))
      ⟨.confirmedAbsent, .confirmedAbsent, .firstOn (date("2022-02-28"))⟩
      76 .established approval .established = (.notBarred, approval) := by
  rw [review_extension _ _ _ _ _ _ _ (by decide) (by decide)]
  cases approval <;> decide

end CnLaw.Semantics.LaborInspectionJointReview

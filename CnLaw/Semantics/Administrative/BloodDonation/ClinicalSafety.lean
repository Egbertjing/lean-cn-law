import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国献血法》从血站采集到临床用血
1997-12-29 通过并公布，1998-10-01 施行。第2、9、10、13、14、19、22条节选。
https://www.fxxq.gov.cn/xqq/file/2023-11-16/17001036281374028e4928a108a34198018bd612a5691edf.pdf

先核提倡范围、健康检查和两次采集，再核供血、用血、费用与两端责任。
采集量与间隔以全血为应用场景。每个环节分别核实同一事件的事实，未核定保留未决。
-/

namespace CnLaw.Semantics.BloodDonation.ClinicalSafety
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 对自愿献血的公民，按已满周岁和健康事实核对国家提倡范围。 -/
@[legal_model] def encouraged : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 2 "2"
       "国家提倡十八周岁至五十五周岁的健康公民自愿献血。"
     methods := [.literal]
     conclusion := "至包含两端，年龄与健康须同时满足。"
     scopeNote := "只判断提倡范围，不能推出采血许可或禁令。"
     externalFacts := ["已满周岁、是否健康。"] },
   fun age healthy => match age with
    | none => FactStatus.undetermined.and healthy
    | some n => (FactStatus.ofBool (decide (18 ≤ n ∧ n ≤ 55))).and healthy⟩

theorem encouraged_iff (age : Option Nat) (h : FactStatus) :
    encouraged.expected age h = .established ↔
      (∃ n, age = some n ∧ 17 < n ∧ n < 56) ∧ h = .established := by
  cases age with
  | none => cases h <;> simp [encouraged, FactStatus.and_eq_established_iff]
  | some n =>
    simp only [encouraged, FactStatus.and_eq_established_iff]
    by_cases e : 18 ≤ n ∧ n ≤ 55 <;> simp [e, FactStatus.ofBool] <;> omega

/-- 首项核必要检查已免费完成，次项核因身体不符而须说明并禁采。 -/
@[legal_model] def screening :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 9 "1"
       "血站对献血者必须免费进行必要的健康检查；身体状况不符合献血条件的，血站应当向其说明情况，不得采集血液。"
     methods := [.literal]
     conclusion := "必要检查与免费分开核实。说明和禁采取决于身体不符合条件。"
     scopeNote := "只查血站。未触发该禁令不能证明可以采血。"
     externalFacts := ["必要检查完成、未收费、身体符合献血条件。"] },
   fun checked free fit => (checked.and free, fit.not)⟩

theorem screening_triggers (c f h : FactStatus) :
    ((screening.expected c f h).1 = .established ↔ c = .established ∧ f = .established) ∧
    ((screening.expected c f h).2 = .established ↔ h = .negated) := by
  cases c <;> cases f <;> cases h <;> decide

/-- 即使属于提倡对象，仍不能跳过具体健康条件核定。 -/
theorem encouragement_no_clearance (age : Option Nat) (h c f : FactStatus)
    (inside : encouraged.expected age h = .established) :
    h = .established ∧ (screening.expected c f .undetermined).2 = .undetermined ∧
    (screening.expected c f .negated).2 = .established :=
  ⟨((encouraged_iff age h).mp inside).2, rfl, rfl⟩

/-- 同一次实际采集，分别返回是否等于一般量、是否超过上限。 -/
@[legal_model] def volume : LegalModel (Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 9 "2"
       "血站对献血者每次采集血液量一般为二百毫升，最多不得超过四百毫升，"
     methods := [.literal]
     conclusion := "一般量不设最低线，超过须严格大于上限。"
     scopeNote := "不判断偏离一般量的医学理由。"
     assumptions := ["以整毫升计，实采记录为零或缺失时无法判断。"] },
   fun ml => match ml with
    | none | some 0 => (.undetermined, .undetermined)
    | some (Nat.succ n) => (.ofBool (decide (n+1 = 200)), .ofBool (decide (400 < n+1)))⟩

theorem volume_limits (n : Nat) :
    ((volume.expected (some n)).1 = .established ↔ n = 200) ∧
    ((volume.expected (some n)).2 = .established ↔ 401 ≤ n) ∧
    ((volume.expected (some n)).2 = .negated ↔ 1 ≤ n ∧ n ≤ 400) := by
  cases n with
  | zero => decide
  | succ n =>
    by_cases a : n + 1 = 200 <;> by_cases b : 400 < n + 1 <;>
      simp only [volume, a, b, decide_true, decide_false, FactStatus.ofBool] <;>
      simp <;> omega

/-- 两次采集的日期已经按先后标记。倒序、缺失、无效日期均待核。 -/
@[legal_model] def interval : LegalModel (Option Ymd → Option Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 9 "2"
       "两次采集间隔期不少于六个月。"
     methods := [.literal]
     conclusion := "不少于包含届满当日，按上次采集日期加六个公历月比较。"
     scopeNote := "只查同一献血者两次全血采集，首次采集无从比较。"
     assumptions := ["无对应日取月末，不按工作日顺延。"]
     externalFacts := ["上次和本次采集日。"] },
   fun prior current => match prior, current with
    | some a, some b =>
      if b.valid && a.le b then
        match a.addMonthsClamped? 6 with
        | some cutoff => .ofBool (cutoff.le b)
        | none => .undetermined
      else .undetermined
    | _, _ => .undetermined⟩

theorem interval_result (a b : Ymd) :
    (interval.expected (some a) (some b) = .established ↔
      b.valid ∧ a.le b ∧ ∃ d, a.addMonthsClamped? 6 = some d ∧ d.le b) ∧
    (interval.expected (some a) (some b) = .undetermined ↔
      b.valid = false ∨ a.le b = false ∨ a.addMonthsClamped? 6 = none) := by
  cases hb : b.valid <;> cases ho : a.le b <;> cases hd : a.addMonthsClamped? 6 with
  | none => simp [interval, hb, ho, hd]
  | some d => cases he : d.le b <;> simp [interval, hb, ho, hd, he, FactStatus.ofBool]

theorem missing_records (d : Option Ymd) (h : FactStatus) :
    interval.expected none d = .undetermined ∧ interval.expected d none = .undetermined ∧
    volume.expected none = (.undetermined, .undetermined) ∧
    volume.expected (some 0) = (.undetermined, .undetermined) ∧
    (encouraged.expected none h = .undetermined ↔ h ≠ .negated) := by
  cases d <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- 任意有效、顺序正确的日期，早于届满日即不足，届满日及以后满足。 -/
theorem cutoff_inclusive (a b d : Ymd) (valid : b.valid) (ordered : a.le b)
    (cutoff : a.addMonthsClamped? 6 = some d) :
    interval.expected (some a) (some b) =
      if d.le b then .established else .negated := by
  cases e : d.le b <;> simp [interval, valid, ordered, cutoff, e, FactStatus.ofBool]

example :
    interval.expected (some ⟨2023,8,31⟩) (some ⟨2024,2,28⟩) = .negated ∧
    interval.expected (some ⟨2023,8,31⟩) (some ⟨2024,2,29⟩) = .established ∧
    interval.expected (some ⟨2023,8,31⟩) (some ⟨2024,3,1⟩) = .established ∧
    interval.expected (some ⟨2023,8,31⟩) (some ⟨2024,2,30⟩) = .undetermined := by decide

/-- 检测记录外层 none 表示未知，内层 none 确认未检，some 表示已检并记录合格状态。
返回漏检和不得向医疗机构供血两项。 -/
@[legal_model] def supply :
    LegalModel (Option (Option FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 10 "3"
       "血站对采集的血液必须进行检测；未经检测或者检测不合格的血液，不得向医疗机构提供。"
     methods := [.literal]
     conclusion := "未检测本身触发供血禁令，已检测则须区分不合格和结论未核。"
     scopeNote := "仅核本款禁令，不推断符合全部供血条件。"
     externalFacts := ["同批血液的检测记录及合格状态。"] },
   fun record => match record with
    | none => (.undetermined, .undetermined)
    | some none => (.established, .established)
    | some (some passed) => (.negated, passed.not)⟩

theorem supply_bar (r : Option (Option FactStatus)) :
    ((supply.expected r).2 = .established ↔ r = some none ∨ r = some (some .negated)) ∧
    ((supply.expected r).2 = .undetermined ↔ r = none ∨ r = some (some .undetermined)) ∧
    ((supply.expected r).1 = .established ↔ r = some none) := by
  rcases r with _ | _ | (_ | _ | _) <;> decide

/-- 医疗机构的漏核与不合标准血液的临床使用禁令。 -/
@[legal_model] def clinical :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 13 "1"
       "医疗机构对临床用血必须进行核查，不得将不符合国家规定标准的血液用于临床。"
     methods := [.literal]
     conclusion := "核查义务独立存在，符合标准与否决定本条用血禁令。"
     scopeNote := "按临床用血时的标准符合情况判断，不能从血站检测直接推定。"
     externalFacts := ["医疗机构是否核查、血液是否符合国家规定标准。"] },
   fun checked conforms => (checked.not, conforms.not)⟩

theorem separate_checks (standard checked : FactStatus) :
    supply.expected (some (some .established)) = (.negated, .negated) ∧
    (clinical.expected .negated standard).1 = .established ∧
    ((clinical.expected checked standard).2 = .established ↔ standard = .negated) := by
  cases checked <;> cases standard <;> decide

/-- 第14条第1款的费用类别。 -/
@[legal_model, legal_non_action] inductive Cost where
  | collection | storage | separation | testing
  deriving DecidableEq, Repr

@[legal_model] def costs : LegalModel (List Cost) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 14 "1"
       "公民临床用血时只交付用于血液的采集、储存、分离、检验等费用；"
     methods := [.literal]
     conclusion := "列出明示的四类血液费用，等字所涉其他项目另核。"
     scopeNote := "仅核项目范围，不核收费标准。" },
   [.collection, .storage, .separation, .testing]⟩

@[legal_model] def costTerms : LegalModel.EnumerationMapping costs :=
  { entries := [("采集", [.collection]), ("储存", [.storage]),
      ("分离", [.separation]), ("检验", [.testing])] }

/-- 第14条第2款中相对于无偿献血者的亲属身份。 -/
@[legal_model, legal_non_action] inductive Kin where
  | spouse | lineal
  deriving DecidableEq, Repr

@[legal_model] def relatives : LegalModel (List Kin) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 14 "2"
       "无偿献血者的配偶和直系亲属临床需要用血时，可以按照省、自治区、直辖市人民政府的规定免交或者减交前款规定的费用。"
     methods := [.literal]
     conclusion := "两类关系各自可进入地方规定的审查。"
     scopeNote := "只列亲属，地方规定的适用与减免程度另核。" },
   [.spouse, .lineal]⟩

@[legal_model] def kinTerms : LegalModel.EnumerationMapping relatives :=
  { entries := [("配偶", [.spouse]), ("直系亲属", [.lineal])] }

/-- 左值为明列项目，右值为其他项目是否已核属前款费用。
返回本人免交和亲属依地方规定可获减免的依据，允许同一人兼有两种身份。 -/
@[legal_model] def relief :
    LegalModel (Sum Cost FactStatus → FactStatus → FactStatus → (Kin → FactStatus) →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 14 "2"
       "无偿献血者临床需要用血时，免交前款规定的费用；无偿献血者的配偶和直系亲属临床需要用血时，可以按照省、自治区、直辖市人民政府的规定免交或者减交前款规定的费用。"
     methods := [.literal, .systematic]
     supporting := [⟨costs.reading.source, .relatedProvision, "前款规定的费用范围。"⟩]
     conclusion := "本人直接免交。亲属须另有适用的省级规定支持所请求的免交或减交。"
     scopeNote := "逐项核对，不推算金额或把减交视为免交。"
     externalFacts := ["费用归属、临床需要、本人无偿献血、亲属关系、地方规定是否支持本项请求。"] },
   fun item need donor kin policy =>
     let covered := match item with
       | .inl c => FactStatus.ofBool (costs.expected.contains c)
       | .inr status => status
     let base := need.and covered
     let family := relatives.expected.foldl (fun s k => s.or (kin k)) FactStatus.negated
     (base.and donor, base.and (family.and policy))⟩

theorem named_relief (c : Cost) (n d p : FactStatus) (k : Kin → FactStatus) :
    ((relief.expected (.inl c) n d k p).1 = .established ↔
      n = .established ∧ d = .established) ∧
    ((relief.expected (.inl c) n d k p).2 = .established ↔
      n = .established ∧ (k .spouse = .established ∨ k .lineal = .established) ∧
      p = .established) := by
  have hc : FactStatus.ofBool (costs.expected.contains c) = .established := by cases c <;> rfl
  have hk : relatives.expected.foldl (fun s i => s.or (k i)) FactStatus.negated = .established ↔
      k .spouse = .established ∨ k .lineal = .established := by
    change (FactStatus.negated.or (k .spouse)).or (k .lineal) = _ ↔ _
    cases k .spouse <;> cases k .lineal <;> decide
  simp only [relief, hc, FactStatus.and_established, FactStatus.and_eq_established_iff, hk,
    and_self]

theorem unresolved_relief (c : Cost) (k : Kin → FactStatus) (h : k .spouse = .established) :
    relief.expected (.inl c) .established .established k .undetermined =
      (.established, .undetermined) ∧
    relief.expected (.inr .undetermined) .established .established k .established =
      (.undetermined, .undetermined) := by
  have hc : FactStatus.ofBool (costs.expected.contains c) = .established := by cases c <;> rfl
  simp only [relief, hc, relatives, List.foldl, h]
  cases k .lineal <;> decide

/-- 已发生的采集。第一项核责令改正，第二项核依法赔偿的触发条件。
主体未确认属于本条时，两项均不作判断。 -/
@[legal_model] def collectionLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 19 "1"
       "血站违反有关操作规程和制度采集血液，由县级以上地方人民政府卫生行政部门责令改正；给献血者健康造成损害的，应当依法赔偿，"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_032", "1998-10-01"⟩ 10 "1"
       "血站采集血液必须严格遵守有关操作规程和制度，", .relatedProvision, "采集操作义务。"⟩]
     conclusion := "血站违规采集触发改正，赔偿另须采集给献血者健康造成损害。"
     scopeNote := "不从采集量直接推定违规，不核处分、刑责或赔偿额。"
     externalFacts := ["血站身份、采集违反有关操作规程和制度、该行为造成的献血者健康损害。"] },
   fun station breach injury =>
     if station = .established then (breach, breach.and injury)
     else (.undetermined, .undetermined)⟩

theorem collection_triggers (s v h : FactStatus) :
    ((collectionLiability.expected s v h).1 = .established ↔
      s = .established ∧ v = .established) ∧
    ((collectionLiability.expected s v h).2 = .established ↔
      s = .established ∧ v = .established ∧ h = .established) := by
  cases s <;> cases v <;> cases h <;> decide

/-- 第13条不合标准的用血禁令与实际用于患者相结合。输出次序同第19条。 -/
@[legal_model] def patientLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1998-10-01"⟩ 22 "1"
       "医疗机构的医务人员违反本法规定，将不符合国家规定标准的血液用于患者的，由县级以上地方人民政府卫生行政部门责令改正；给患者健康造成损害的，应当依法赔偿，"
     methods := [.literal, .systematic]
     supporting := [⟨clinical.reading.source, .relatedProvision, "使用不符合国家规定标准的血液违反第13条。"⟩]
     conclusion := "不合标准且实际用于患者触发改正。赔偿还须造成患者健康损害。"
     scopeNote := "主体限医疗机构的医务人员。否认用血却确认该用血致害时两项待核。漏核本身不足以证明使用不合标准血液。不核处分、刑责或赔偿额。"
     externalFacts := ["医务人员身份、实际用于患者、血液符合国家规定标准、该用血造成的患者健康损害。"] },
   fun staff used conforms injury =>
     if staff = .established ∧ ¬(used = .negated ∧ injury = .established) then
       let violation := used.and (clinical.expected .undetermined conforms).2
       (violation, violation.and injury)
     else (.undetermined, .undetermined)⟩

theorem patient_triggers (s u c h : FactStatus) :
    ((patientLiability.expected s u c h).1 = .established ↔
      s = .established ∧ u = .established ∧ c = .negated) ∧
    ((patientLiability.expected s u c h).2 = .established ↔
      s = .established ∧ u = .established ∧ c = .negated ∧ h = .established) := by
  cases s <;> cases u <;> cases c <;> cases h <;> decide

theorem unconfirmed_actor (s v u c h : FactStatus) (hs : s ≠ .established) :
    collectionLiability.expected s v h = (.undetermined, .undetermined) ∧
    patientLiability.expected s u c h = (.undetermined, .undetermined) := by
  simp [collectionLiability, patientLiability, hs]

theorem conflicting_use (s c : FactStatus) :
    patientLiability.expected s .negated c .established = (.undetermined, .undetermined) := by
  cases s <;> rfl

theorem harm_pending (checkStatus : FactStatus) :
    (clinical.expected checkStatus .negated).2 = .established ∧
    patientLiability.expected .established .established .negated .undetermined =
      (.established, .undetermined) ∧
    collectionLiability.expected .established .established .undetermined =
      (.established, .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

-- 核对主引和第19条采集义务辅引的条款位置，防止计算未变却误引相邻条文。
example :
    ([encouraged.reading.source, screening.reading.source, volume.reading.source,
      interval.reading.source, supply.reading.source, clinical.reading.source,
      costs.reading.source, relatives.reading.source, relief.reading.source,
      collectionLiability.reading.source, patientLiability.reading.source] ++
      collectionLiability.reading.supporting.map (·.source)).map
        (fun s => (s.provision.article, s.provision.paragraph)) =
    [(2,"2"), (9,"1"), (9,"2"), (9,"2"), (10,"3"), (13,"1"),
     (14,"1"), (14,"2"), (14,"2"), (19,"1"), (22,"1"), (10,"1")] := by decide

end CnLaw.Semantics.BloodDonation.ClinicalSafety

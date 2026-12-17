import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国国防教育法：全民国防教育日、国防教育基地与法律责任

- 正式法名：《中华人民共和国国防教育法》（`cn_04_038`）
- 版本与施行日：2024年9月13日第十四届全国人民代表大会常务委员会第十一次会议修订通过，自2024年9月21日起施行（edition: `"2024-09-21"`）
- 已建模条款：第12条、第27条第2款（结合第42条）、第31条第1款与第4款、第36条、第37条（配合第30条）、第38条、第39条、第41条

## 阅读导航
1. 第12条：全民国防教育日的公历计算与唯一性（每年九月第三个星期六）。
2. 第27条第2款：国防教育基地对军队人员、退役军人、学生及全民国防教育日向社会的免费开放义务。
3. 第31条第1款、第4款：国防教育基地的五项命名条件、设区的市级以上会同同级军事机关权限及撤销命名。
4. 第36—39条、第41条：法律责任的分层触发、第36条与第37条对“不适用处分的人员”兜底条款的不对称，以及第38条与第39条在责令改正/制止与民事责任要件上的差异。

## 共用计算口径与边界
- 日期采用 `CnLaw.TimePeriod.Ymd` 与 `Ymd.dayOfWeek?`；非法公历日期一律返回未定（`none` / `.undetermined`）。
- 事实状态采用 `CnLaw.Organization.FactStatus` 三值逻辑，未核定事实不推定成立或否定。
- 命名条件中的“明确”“健全”“相应”“必要”“显著”以及“拒不改正”“造成恶劣影响”“构成违反治安管理行为”“构成犯罪”等事实认定均须外部核实，本模型只刻画法定条件与法律后果之间的确定性逻辑结构。
- 本模型不自动定性第36条未设“不适用处分的人员”兜底条款属于立法瑕疵还是有意留白，仅显性证出其与第37条的文本分歧，留待法学复核。
-/

namespace CnLaw.Semantics.Administrative.DefenseEducation.BasesAndLiability

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod

/-! ## 第12条：全民国防教育日 -/

@[legal_source] def source2024Art12 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 12, "1"⟩
  quotation := "每年九月的第三个星期六为全民国防教育日。"

@[legal_source] def source2024Art42 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 42, "1"⟩
  quotation := "本法自2024年9月21日起施行。"

/-- 将星期几映射为 0（周一）至 6（周日），用于由九月一日星期数计算第三个星期六。 -/
@[legal_auxiliary "公历星期序号的纯算术编码，不承载具体法律判断"]
def weekdayIndex : DayOfWeek → Nat
  | .monday => 0
  | .tuesday => 1
  | .wednesday => 2
  | .thursday => 3
  | .friday => 4
  | .saturday => 5
  | .sunday => 6

/-- 判断公历日期是否为第12条规定的全民国防教育日（每年九月第三个星期六）。
九月第三个星期六必落于 15 日至 21 日之间；非法公历日期返回 `none`。 -/
@[legal_model] def isDefenseEducationDay (d : Ymd) : Option Bool :=
  if !d.valid then none
  else
    some (d.month == 9 && decide (15 ≤ d.day) && decide (d.day ≤ 21) &&
      d.dayOfWeek? == some .saturday)

/-- 计算给定年份（`year ≥ 1`）的全民国防教育日公历日期；`year = 0` 返回 `none`。 -/
@[legal_model] def defenseEducationDay? (year : Nat) : Option Ymd :=
  if year == 0 then none
  else
    let sep1 : Ymd := { year := year, month := 9, day := 1 }
    match sep1.dayOfWeek? with
    | none => none
    | some dow =>
      let firstSatOffset := (5 + 7 - weekdayIndex dow) % 7
      some { year := year, month := 9, day := 1 + firstSatOffset + 14 }

@[legal_model] def isDefenseEducationDayBinding : LegalModel (Ymd → Option Bool) :=
  ⟨{ source := source2024Art12
     methods := [.literal]
     conclusion := "有效公历日期为每年九月第三个星期六当且仅当月份为9、日期在15至21日且星期为星期六。"
     scopeNote := "仅判定公历日期是否符合第12条；非法日期返回 none，不推定具体活动安排。"
     assumptions := ["采用公历（proleptic Gregorian calendar）及 Ymd.dayOfWeek? 星期计算。"] },
   isDefenseEducationDay⟩

@[legal_model] def defenseEducationDayBinding : LegalModel (Nat → Option Ymd) :=
  ⟨{ source := source2024Art12
     methods := [.literal]
     conclusion := "对任一公历正年份，由该年九月一日的星期数可唯一算出当年九月第三个星期六。"
     scopeNote := "仅计算第12条法定纪念日日期；不涵盖2001年设立前年份的制度溯及力。"
     supporting := [⟨source2024Art42, .relatedProvision, "2024年修订版自2024年9月21日施行，当日恰为2024年全民国防教育日。"⟩]
     assumptions := ["年份为公历正整数（year ≥ 1）；year = 0 视为无效输入返回 none。"] },
   defenseEducationDay?⟩

@[legal_auxiliary "辅助算术：九月任一日与九月一日的公历序数差等于 day - 1"]
private theorem sep_ordinal_eq (y d : Nat) :
    Ymd.toOrdinal { year := y, month := 9, day := d } =
      Ymd.toOrdinal { year := y, month := 9, day := 1 } - 1 + d := by
  simp [Ymd.toOrdinal]

@[legal_auxiliary "辅助算术：九月一日（year ≥ 1）必为有效公历日期"]
private theorem sep1_valid (year : Nat) (hy : 1 ≤ year) :
    Ymd.valid { year := year, month := 9, day := 1 } = true := by
  simp [Ymd.valid, daysInMonth]
  omega

@[legal_auxiliary "辅助算术：九月 1 至 30 日（year ≥ 1）必为有效公历日期"]
private theorem sep_day_valid (year day : Nat) (hy : 1 ≤ year) (hd1 : 1 ≤ day) (hd2 : day ≤ 30) :
    Ymd.valid { year := year, month := 9, day := day } = true := by
  simp [Ymd.valid, daysInMonth]
  omega

@[legal_auxiliary "辅助算术：九月一日序数至少为 1"]
private theorem sep1_ordinal_pos (year : Nat) :
    1 ≤ Ymd.toOrdinal { year := year, month := 9, day := 1 } := by
  simp [Ymd.toOrdinal]

/-- 非法公历日期在 `isDefenseEducationDay` 下返回 `none`（防静默误判）。 -/
theorem isDefenseEducationDay_invalid_none (d : Ymd) (h : d.valid = false) :
    isDefenseEducationDay d = none := by
  simp [isDefenseEducationDay, h]

/-- 任意有效公历年份（`year ≥ 1`）均存在唯一由 `defenseEducationDay?` 给出的九月第三个星期六，
且该日有效、落于 9 月 15—21 日、星期为星期六，并满足 `isDefenseEducationDay = some true`。 -/
theorem defenseEducationDay_spec (year : Nat) (hy : 1 ≤ year) :
    ∃ d : Ymd,
      defenseEducationDay? year = some d ∧
      d.valid = true ∧
      d.year = year ∧
      d.month = 9 ∧
      15 ≤ d.day ∧ d.day ≤ 21 ∧
      d.dayOfWeek? = some .saturday ∧
      isDefenseEducationDay d = some true := by
  have hy0 : (year == 0) = false := by
    cases year with
    | zero => omega
    | succ n => rfl
  have hv1 := sep1_valid year hy
  have hord1 := sep1_ordinal_pos year
  have hlt : (Ymd.toOrdinal { year := year, month := 9, day := 1 } - 1) % 7 < 7 :=
    Nat.mod_lt _ (by omega)
  generalize hmod : (Ymd.toOrdinal { year := year, month := 9, day := 1 } - 1) % 7 = r at hlt
  have hcase : ∀ (day : Nat) (dow : DayOfWeek),
      Ymd.dayOfWeek? { year := year, month := 9, day := 1 } = some dow →
      1 + (5 + 7 - weekdayIndex dow) % 7 + 14 = day →
      15 ≤ day → day ≤ 21 →
      (Ymd.toOrdinal { year := year, month := 9, day := day } - 1) % 7 = 5 →
      ∃ d : Ymd,
        defenseEducationDay? year = some d ∧
        d.valid = true ∧ d.year = year ∧ d.month = 9 ∧
        15 ≤ d.day ∧ d.day ≤ 21 ∧ d.dayOfWeek? = some .saturday ∧
        isDefenseEducationDay d = some true := by
    intro day dow hdow1 hday hd1 hd2 hsat
    have hv := sep_day_valid year day hy (by omega) (by omega)
    have hdow : Ymd.dayOfWeek? { year := year, month := 9, day := day } = some .saturday := by
      simp [Ymd.dayOfWeek?, hv, hsat]
    refine ⟨{ year := year, month := 9, day := day }, ?_, hv, rfl, rfl, hd1, hd2, hdow, ?_⟩
    · simp [defenseEducationDay?, hy0, hdow1, hday]
    · simp [isDefenseEducationDay, hv, hd1, hd2, hdow]
  match r, hlt with
  | 0, _ => exact hcase 20 .monday (by simp [Ymd.dayOfWeek?, hv1, hmod]) rfl (by omega) (by omega) (by rw [sep_ordinal_eq]; omega)
  | 1, _ => exact hcase 19 .tuesday (by simp [Ymd.dayOfWeek?, hv1, hmod]) rfl (by omega) (by omega) (by rw [sep_ordinal_eq]; omega)
  | 2, _ => exact hcase 18 .wednesday (by simp [Ymd.dayOfWeek?, hv1, hmod]) rfl (by omega) (by omega) (by rw [sep_ordinal_eq]; omega)
  | 3, _ => exact hcase 17 .thursday (by simp [Ymd.dayOfWeek?, hv1, hmod]) rfl (by omega) (by omega) (by rw [sep_ordinal_eq]; omega)
  | 4, _ => exact hcase 16 .friday (by simp [Ymd.dayOfWeek?, hv1, hmod]) rfl (by omega) (by omega) (by rw [sep_ordinal_eq]; omega)
  | 5, _ => exact hcase 15 .saturday (by simp [Ymd.dayOfWeek?, hv1, hmod]) rfl (by omega) (by omega) (by rw [sep_ordinal_eq]; omega)
  | 6, _ => exact hcase 21 .sunday (by simp [Ymd.dayOfWeek?, hv1, hmod]) rfl (by omega) (by omega) (by rw [sep_ordinal_eq]; omega)

/-- 唯一性定理：对任意有效公历日期 `d`，其为全民国防教育日当且仅当其等于 `defenseEducationDay? d.year`。 -/
theorem isDefenseEducationDay_iff (d : Ymd) (hv : d.valid = true) :
    isDefenseEducationDay d = some true ↔ defenseEducationDay? d.year = some d := by
  have hy : 1 ≤ d.year := by
    simp [Ymd.valid] at hv
    exact hv.1
  constructor
  · intro htrue
    simp [isDefenseEducationDay, hv] at htrue
    rcases htrue with ⟨⟨⟨hm, hd1⟩, hd2⟩, hdow⟩
    obtain ⟨d', hdef, _, hy', hm', hd1', hd2', hdow', _⟩ := defenseEducationDay_spec d.year hy
    rw [hdef]
    congr 1
    -- Both d and d' are in year d.year, month 9, days in [15, 21], and both are Saturday.
    have hord_d : (d.toOrdinal - 1) % 7 = 5 := by
      simp [Ymd.dayOfWeek?, hv] at hdow
      split at hdow <;> cases hdow
      rename_i hmatch
      exact hmatch
    have hv' : d'.valid = true := sep_day_valid d.year d'.day hy (by omega) (by omega) |> fun h => by
      cases d'; simp at hy' hm'; subst hy'; subst hm'; exact h
    have hord_d' : (d'.toOrdinal - 1) % 7 = 5 := by
      simp [Ymd.dayOfWeek?, hv'] at hdow'
      split at hdow' <;> cases hdow'
      rename_i hmatch
      exact hmatch
    have hdiff : d.day = d'.day := by
      cases d with | mk y m day =>
      cases d' with | mk y' m' day' =>
      simp at hm hy' hm' hd1 hd2 hd1' hd2' hord_d hord_d' ⊢
      rw [hm] at hord_d
      rw [hy', hm'] at hord_d'
      have ho1 := sep_ordinal_eq y day
      have ho2 := sep_ordinal_eq y day'
      have hpos := sep1_ordinal_pos y
      rw [ho1] at hord_d
      rw [ho2] at hord_d'
      omega
    cases d; cases d'; simp at hm hy' hm' hdiff; subst hm; subst hy'; subst hm'; subst hdiff; rfl
  · intro hdef
    obtain ⟨d', hdef', _, _, _, _, _, _, htrue'⟩ := defenseEducationDay_spec d.year hy
    rw [hdef'] at hdef
    cases hdef
    exact htrue'

/-! ## 第27条第2款：国防教育基地免费开放义务 -/

@[legal_source] def source2024Art27p2 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 27, "2"⟩
  quotation := "国防教育基地应当对军队人员、退役军人和学生免费开放，在全民国防教育日向社会免费开放。"

@[legal_source] def source2024Art27p1 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 27, "1"⟩
  quotation := "英雄烈士纪念设施、革命旧址和其他具有国防教育功能的博物馆、纪念馆、科技馆、文化馆、青少年宫等场所，应当为公民接受国防教育提供便利，对有组织的国防教育活动实行免费或者优惠。"

/-- 第27条第2款区分的四类参观主体：军队人员、退役军人、学生及一般社会公众。 -/
@[legal_model, legal_non_action] inductive VisitorCategory where
  | militaryPersonnel
  | veteran
  | student
  | generalPublic
  deriving DecidableEq

/-- 第27条第2款明列涉及的四类开放对象。 -/
@[legal_model] def art27VisitorCategories : List VisitorCategory :=
  [.militaryPersonnel, .veteran, .student, .generalPublic]

@[legal_model] def art27VisitorCategoriesBinding : LegalModel (List VisitorCategory) :=
  ⟨{ source := source2024Art27p2
     methods := [.literal]
     conclusion := "第27条第2款区分对军队人员、退役军人和学生的常态免费开放，以及在全民国防教育日面向社会的免费开放。"
     scopeNote := "仅列明第27条第2款涉及的四类参观对象，不涵盖第27条第1款非基地场所的优惠范围。" },
   art27VisitorCategories⟩

@[legal_model] def art27VisitorCategoriesMapping :
    LegalModel.EnumerationMapping art27VisitorCategoriesBinding :=
  { entries := [("军队人员", [.militaryPersonnel]), ("退役军人", [.veteran]),
      ("学生", [.student]), ("社会", [.generalPublic])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断被命名的国防教育基地在指定公历日期对给定主体是否负有第27条第2款规定的免费开放义务。
2024年9月21日施行前、日期非法或基地身份未核定时返回 `.undetermined`。 -/
@[legal_model] def baseFreeAdmissionRequired
    (isDesignatedBase : FactStatus) (visitor : VisitorCategory) (date : Ymd) : FactStatus :=
  if date.lt ⟨2024, 9, 21⟩ then .undetermined
  else
    match isDefenseEducationDay date with
    | none => .undetermined
    | some isDay =>
      match isDesignatedBase with
      | .negated => .negated
      | .undetermined => .undetermined
      | .established =>
        match visitor with
        | .militaryPersonnel | .veteran | .student => .established
        | .generalPublic => if isDay then .established else .negated

@[legal_model] def baseFreeAdmissionBinding :
    LegalModel (FactStatus → VisitorCategory → Ymd → FactStatus) :=
  ⟨{ source := source2024Art27p2
     methods := [.literal, .systematic]
     conclusion := "已命名的国防教育基地自2024年9月21日起在任一有效公历日期均应对军队人员、退役军人和学生免费开放；对一般社会公众则在全民国防教育日负有免费开放义务。"
     scopeNote := "施行前或日期非法时返回未定，旧法及其他优待依据另核；返回 .negated 不否定场所依第27条第1款或地方政策自行免费或优惠开放。"
     supporting := [
       ⟨source2024Art42, .relatedProvision, "本版第27条第2款自2024年9月21日起施行。"⟩,
       ⟨source2024Art12, .relatedProvision, "全民国防教育日由第12条确定为每年九月第三个星期六。"⟩,
       ⟨source2024Art27p1, .relatedProvision, "对照非基地场所对有组织的国防教育活动实行免费或者优惠的规则。"⟩]
     externalFacts := ["场所是否已依法被命名为国防教育基地。", "参观者的军队人员、退役军人或学生身份证明。"] },
   baseFreeAdmissionRequired⟩

/-- 军队人员、退役军人、学生自本版施行日起在已命名基地的任意有效日期均享有第27条第2款免费开放待遇。 -/
theorem baseFreeAdmission_priority_groups (v : VisitorCategory) (d : Ymd)
    (hv : d.valid = true) (he : d.lt ⟨2024, 9, 21⟩ = false)
    (hp : v = .militaryPersonnel ∨ v = .veteran ∨ v = .student) :
    baseFreeAdmissionRequired .established v d = .established := by
  rcases hp with rfl | rfl | rfl <;> simp [baseFreeAdmissionRequired, isDefenseEducationDay, hv, he]

/-- 本版施行后（含施行日），已命名基地对一般社会公众负有第27条第2款免费开放义务，当且仅当当日为全民国防教育日。 -/
theorem baseFreeAdmission_public_iff (d : Ymd) (hv : d.valid = true)
    (he : d.lt ⟨2024, 9, 21⟩ = false) :
    baseFreeAdmissionRequired .established .generalPublic d = .established ↔
      defenseEducationDay? d.year = some d := by
  rw [← isDefenseEducationDay_iff d hv]
  simp only [baseFreeAdmissionRequired, he, Bool.false_eq_true, ↓reduceIte]
  cases h : isDefenseEducationDay d with
  | none =>
    simp [isDefenseEducationDay, hv] at h
  | some b =>
    cases b <;> simp

/-- 基地命名状态未核定时，免费开放义务保持未定。 -/
theorem baseFreeAdmission_unknown_base (v : VisitorCategory) (d : Ymd) :
    baseFreeAdmissionRequired .undetermined v d = .undetermined := by
  unfold baseFreeAdmissionRequired
  split
  · rfl
  · cases isDefenseEducationDay d <;> rfl

/-- 施行前不依本版推断任何基地或访客的免费待遇，旧法及其他依据另核。 -/
theorem baseFreeAdmission_before_effective (base : FactStatus) (v : VisitorCategory) (d : Ymd)
    (h : d.lt ⟨2024, 9, 21⟩ = true) :
    baseFreeAdmissionRequired base v d = .undetermined := by
  simp [baseFreeAdmissionRequired, h]

theorem baseFreeAdmission_invalid_date (base : FactStatus) (v : VisitorCategory) (d : Ymd)
    (h : d.valid = false) :
    baseFreeAdmissionRequired base v d = .undetermined := by
  simp [baseFreeAdmissionRequired, isDefenseEducationDay, h]

/-! ## 第31条第1款、第4款：国防教育基地的命名条件、权限与撤销命名 -/

@[legal_source] def source2024Art31p1 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 31, "1"⟩
  quotation := "具备下列条件的场所，可以由设区的市级以上全民国防教育主管部门会同同级军事机关命名为国防教育基地："

@[legal_source] def source2024Art31p4 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 31, "4"⟩
  quotation := "被命名的国防教育基地不再具备本条第一款规定条件的，由命名机关撤销命名。"

@[legal_source] def source2024Art5p2 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 5, "2"⟩
  quotation := "县级以上地方全民国防教育主管部门负责本行政区域内国防教育工作的指导、监督和统筹协调；其他有关部门在规定的职责范围内开展国防教育工作。驻地军事机关协同地方全民国防教育主管部门开展国防教育。"

/-- 行政层级分类（限定于本法第31条第1款权限层级判断）。 -/
@[legal_model, legal_non_action] inductive AdminLevel where
  | belowCounty
  | county
  | prefectureCity
  | provincial
  | central
  deriving DecidableEq

attribute [legal_auxiliary "用于表达低于设区的市级的乡镇/街道层级以验证越权边界，非第31条第1款明列命名主体"]
  AdminLevel.belowCounty
attribute [legal_auxiliary "用于表达县级层级以对照第5条第2款与第31条第1款权限边界，非第31条第1款明列命名主体"]
  AdminLevel.county

/-- 第31条第1款有权命名国防教育基地的主管部门层级：设区的市级以上。 -/
@[legal_model] def namingAuthorityLevels : List AdminLevel :=
  [.prefectureCity, .provincial, .central]

@[legal_model] def namingAuthorityLevelsBinding : LegalModel (List AdminLevel) :=
  ⟨{ source := source2024Art31p1
     methods := [.literal, .systematic]
     conclusion := "设区的市级以上包含设区的市级、省级和中央级，不包含县级及以下。"
     scopeNote := "仅限第31条第1款国防教育基地命名权限层级；第5条第2款的县级主管职责另行适用。"
     supporting := [⟨source2024Art5p2, .relatedProvision, "对照第5条第2款县级以上主管部门的一般指导协调职责。"⟩] },
   namingAuthorityLevels⟩

@[legal_model] def namingAuthorityLevelsMapping :
    LegalModel.EnumerationMapping namingAuthorityLevelsBinding :=
  { entries := [("设区的市级以上", [.prefectureCity, .provincial, .central])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第31条第1款第（一）至（五）项规定的五项基地条件事实状态。 -/
@[legal_model] structure BaseQualification where
  clearTheme : FactStatus
  soundManagement : FactStatus
  adequateFacilities : FactStatus
  necessaryFunding : FactStatus
  significantSocialEffect : FactStatus
  deriving DecidableEq

/-- 三值合取：任一条件被否定则整体否定，全部成立才成立，其余保留未定。 -/
@[legal_auxiliary "三值 Kleene 逻辑合取算子，不含具体法律规则判断"]
def factAnd (a b : FactStatus) : FactStatus :=
  match a, b with
  | .negated, _ | _, .negated => .negated
  | .established, .established => .established
  | _, _ => .undetermined

/-- 判断场所是否具备第31条第1款规定的全部五项条件。 -/
@[legal_model] def baseConditionsMet (q : BaseQualification) : FactStatus :=
  factAnd q.clearTheme
    (factAnd q.soundManagement
      (factAnd q.adequateFacilities
        (factAnd q.necessaryFunding q.significantSocialEffect)))

/-- 判断拟命名机关是否依法具备第31条第1款命名国防教育基地的实质与主体条件。
注：法条用语为“可以……命名”，返回 `.established` 仅表示具备法定命名资格与权限，不构成必须命名的羁束义务。 -/
@[legal_model] def canNameDefenseBase
    (q : BaseQualification) (level : AdminLevel) (jointWithSameLevelMilitary : FactStatus) : FactStatus :=
  let levelOk : FactStatus := if namingAuthorityLevels.contains level then .established else .negated
  factAnd (baseConditionsMet q) (factAnd levelOk jointWithSameLevelMilitary)

/-- 判断是否触发第31条第4款由命名机关撤销国防教育基地命名的法定要求。 -/
@[legal_model] def mustRevokeDefenseBase
    (isCurrentlyNamed : FactStatus) (q : BaseQualification) (actingIsNamingOrgan : FactStatus) : FactStatus :=
  let lostCondition : FactStatus :=
    match baseConditionsMet q with
    | .negated => .established
    | .established => .negated
    | .undetermined => .undetermined
  factAnd isCurrentlyNamed (factAnd lostCondition actingIsNamingOrgan)

@[legal_model] def canNameDefenseBaseBinding :
    LegalModel (BaseQualification → AdminLevel → FactStatus → FactStatus) :=
  ⟨{ source := source2024Art31p1
     methods := [.literal]
     conclusion := "具备第31条第1款全部五项条件，且由设区的市级以上全民国防教育主管部门会同同级军事机关实施，方具备法定命名资格与权限。"
     scopeNote := "法条采用“可以”表述，具备条件不推出必须命名；任一条件缺失、层级低于设区的市级或未会同同级军事机关均不具备命名权限。"
     supporting := [
       ⟨⟨⟨.registered "cn_04_038", "2024-09-21", 31, "1.1"⟩, "（一）有明确的国防教育主题内容；"⟩, .relatedProvision, "第一项条件。"⟩,
       ⟨⟨⟨.registered "cn_04_038", "2024-09-21", 31, "1.2"⟩, "（二）有健全的管理机构和规章制度；"⟩, .relatedProvision, "第二项条件。"⟩,
       ⟨⟨⟨.registered "cn_04_038", "2024-09-21", 31, "1.3"⟩, "（三）有相应的国防教育设施；"⟩, .relatedProvision, "第三项条件。"⟩,
       ⟨⟨⟨.registered "cn_04_038", "2024-09-21", 31, "1.4"⟩, "（四）有必要的经费保障；"⟩, .relatedProvision, "第四项条件。"⟩,
       ⟨⟨⟨.registered "cn_04_038", "2024-09-21", 31, "1.5"⟩, "（五）有显著的社会教育效果。"⟩, .relatedProvision, "第五项条件。"⟩]
     externalFacts := ["五项实质条件的评估结论。", "同级军事机关是否实际会同命名。"] },
   canNameDefenseBase⟩

@[legal_model] def mustRevokeDefenseBaseBinding :
    LegalModel (FactStatus → BaseQualification → FactStatus → FactStatus) :=
  ⟨{ source := source2024Art31p4
     methods := [.literal]
     conclusion := "已被命名的国防教育基地丧失第31条第1款任一项条件时，由原命名机关撤销命名。"
     scopeNote := "仅判断第31条第4款由原命名机关撤销的条件；上级机关能否依监督权直接撤销须另查行政组织法规定。"
     supporting := [⟨source2024Art31p1, .relatedProvision, "撤销所参照的五项条件见第31条第1款。"⟩]
     externalFacts := ["场所当前是否处于已命名状态。", "作出撤销决定的机关是否为原命名机关。"] },
   mustRevokeDefenseBase⟩

@[legal_auxiliary "辅助逻辑：factAnd 结果为 established 当且仅当两参数均为 established"]
private theorem factAnd_eq_established (a b : FactStatus) :
    factAnd a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [factAnd]

/-- 命名资格与权限成立当且仅当五项条件全部成立、机关层级为设区的市级以上且会同同级军事机关。 -/
theorem canNameDefenseBase_iff (q : BaseQualification) (level : AdminLevel) (joint : FactStatus) :
    canNameDefenseBase q level joint = .established ↔
      q.clearTheme = .established ∧
      q.soundManagement = .established ∧
      q.adequateFacilities = .established ∧
      q.necessaryFunding = .established ∧
      q.significantSocialEffect = .established ∧
      (level = .prefectureCity ∨ level = .provincial ∨ level = .central) ∧
      joint = .established := by
  simp only [canNameDefenseBase, baseConditionsMet, factAnd_eq_established, namingAuthorityLevels]
  cases level <;> simp [and_assoc]

/-- 县级主管部门即使满足全部五项条件并会同驻地军事机关，亦无权依第31条第1款命名国防教育基地。 -/
theorem countyLevel_cannot_name_base (q : BaseQualification) (joint : FactStatus) :
    canNameDefenseBase q .county joint = .negated := by
  simp only [canNameDefenseBase, namingAuthorityLevels]
  cases baseConditionsMet q <;> cases joint <;> rfl

/-- 撤销命名触发当且仅当场所已被命名、原命名机关行事，且五项条件中至少有一项不再具备。 -/
theorem mustRevokeDefenseBase_iff (named : FactStatus) (q : BaseQualification) (isNamingOrgan : FactStatus) :
    mustRevokeDefenseBase named q isNamingOrgan = .established ↔
      named = .established ∧
      (q.clearTheme = .negated ∨ q.soundManagement = .negated ∨ q.adequateFacilities = .negated ∨
        q.necessaryFunding = .negated ∨ q.significantSocialEffect = .negated) ∧
      isNamingOrgan = .established := by
  simp only [mustRevokeDefenseBase, baseConditionsMet, factAnd_eq_established]
  cases named <;> cases isNamingOrgan <;>
    cases q.clearTheme <;> cases q.soundManagement <;> cases q.adequateFacilities <;>
    cases q.necessaryFunding <;> cases q.significantSocialEffect <;>
    simp [factAnd]

/-! ## 第五章 法律责任（第36—39条、第41条） -/

@[legal_source] def source2024Art30 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 30, "1"⟩
  quotation := "国防教育经费和企业事业组织、社会组织、个人资助国防教育的财产，必须用于国防教育事业，任何单位或者个人不得侵占、挪用、克扣。"

@[legal_source] def source2024Art36 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 36, "1"⟩
  quotation := "国家机关、人民团体、企业事业组织以及社会组织和其他组织违反本法规定，拒不开展国防教育活动的，由有关部门或者上级机关给予批评教育，并责令限期改正；拒不改正，造成恶劣影响的，对负有责任的领导人员和直接责任人员依法给予处分。"

@[legal_source] def source2024Art37 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 37, "1"⟩
  quotation := "违反本法规定，侵占、挪用、克扣国防教育经费或者企业事业组织、社会组织、个人资助的国防教育财产的，由有关主管部门责令限期归还；对负有责任的领导人员和直接责任人员依法给予处分。不适用处分的人员，由有关主管部门依法予以处理。"

@[legal_source] def source2024Art38 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 38, "1"⟩
  quotation := "侵占、破坏国防教育基地设施，损毁展品、器材的，由有关主管部门给予批评教育，并责令限期改正；有关责任人应当依法承担相应的民事责任；构成违反治安管理行为的，依法给予治安管理处罚。"

@[legal_source] def source2024Art39 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 39, "1"⟩
  quotation := "寻衅滋事，扰乱国防教育工作和活动秩序的，或者盗用国防教育名义骗取钱财的，由有关主管部门给予批评教育，并予以制止；造成人身、财产或者其他损害的，应当依法承担相应的民事责任；构成违反治安管理行为的，依法给予治安管理处罚。"

@[legal_source] def source2024Art41 : SourceText where
  provision := ⟨.registered "cn_04_038", "2024-09-21", 41, "1"⟩
  quotation := "违反本法规定，构成犯罪的，依法追究刑事责任。"

/-- 责任人员是否属于依法适用处分（行政处分/政务处分等）的范围。 -/
@[legal_model, legal_non_action] inductive PersonnelSanctionScope where
  | subjectToSanction
  | notSubjectToSanction
  deriving DecidableEq

@[legal_model] def art37PersonnelScopes : List PersonnelSanctionScope :=
  [.subjectToSanction, .notSubjectToSanction]

@[legal_model] def art37PersonnelScopesBinding : LegalModel (List PersonnelSanctionScope) :=
  ⟨{ source := source2024Art37
     methods := [.literal]
     conclusion := "第37条显式区分适用处分的人员与不适用处分的人员两类责任主体范围。"
     scopeNote := "人员是否适用处分依公职人员政务处分法等外部规范认定，本枚举仅反映法定二分。" },
   art37PersonnelScopes⟩

@[legal_model] def art37PersonnelScopesMapping :
    LegalModel.EnumerationMapping art37PersonnelScopesBinding :=
  { entries := [("依法给予处分", [.subjectToSanction]), ("不适用处分的人员", [.notSubjectToSanction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第30条与第37条禁止的三类侵害国防教育经费或资助财产行为类别。 -/
@[legal_model, legal_action] inductive FundMisconduct where
  | encroach
  | misappropriate
  | withhold
  deriving DecidableEq

@[legal_model] def art37FundMisconducts : List FundMisconduct :=
  [.encroach, .misappropriate, .withhold]

@[legal_model] def art37FundMisconductsBinding : LegalModel (List FundMisconduct) :=
  ⟨{ source := source2024Art37
     methods := [.literal]
     conclusion := "第37条明列侵占、挪用、克扣三类违法行为，与第30条禁止条款对应。"
     scopeNote := "仅限第30条、第37条明列三类行为；其他违反财务管理规定的行为须另行核查。"
     supporting := [⟨source2024Art30, .relatedProvision, "第30条正面禁止侵占、挪用、克扣。"⟩] },
   art37FundMisconducts⟩

@[legal_model] def art37FundMisconductsMapping :
    LegalModel.EnumerationMapping art37FundMisconductsBinding :=
  { entries := [("侵占", [.encroach]), ("挪用", [.misappropriate]), ("克扣", [.withhold])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def fundMisconductActionConcepts :
    LegalModel (FundMisconduct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := source2024Art37
     methods := [.literal, .systematic]
     conclusion := "分别映射侵占、挪用、克扣三种行为，保留各自的动作类别。"
     scopeNote := "仅限本条所涉国防教育经费和资助财产，不据动作类别推定个人责任或处置措施。"
     supporting := [⟨source2024Art30, .relatedProvision, "第30条禁止上述三种行为。"⟩] },
   fun
     | .encroach => [.encroach]
     | .misappropriate => [.misappropriate]
     | .withhold => [.withhold]⟩

/-- 第五章法律责任（第36—39条、第41条）规定的各类法律责任与处置措施。 -/
@[legal_model, legal_action] inductive LiabilityMeasure where
  | criticizeAndEducate
  | orderRectification
  | orderReturn
  | stopConduct
  | disciplinarySanction
  | statutoryHandling
  | civilLiability
  | publicSecurityPenalty
  | criminalLiability
  deriving DecidableEq

@[legal_model] def art36ListedMeasures : List LiabilityMeasure :=
  [.criticizeAndEducate, .orderRectification, .disciplinarySanction]

@[legal_model] def art36ListedMeasuresBinding : LegalModel (List LiabilityMeasure) :=
  ⟨{ source := source2024Art36
     methods := [.literal]
     conclusion := "第36条明列批评教育、责令限期改正以及对负有责任人员依法给予处分三项措施，未设“不适用处分的人员”兜底处理。"
     scopeNote := "仅限第36条条文范围。" },
   art36ListedMeasures⟩

@[legal_model] def art36ListedMeasuresMapping :
    LegalModel.EnumerationMapping art36ListedMeasuresBinding :=
  { entries := [("给予批评教育", [.criticizeAndEducate]),
      ("责令限期改正", [.orderRectification]),
      ("依法给予处分", [.disciplinarySanction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art37ListedMeasures : List LiabilityMeasure :=
  [.orderReturn, .disciplinarySanction, .statutoryHandling]

@[legal_model] def art37ListedMeasuresBinding : LegalModel (List LiabilityMeasure) :=
  ⟨{ source := source2024Art37
     methods := [.literal]
     conclusion := "第37条明列责令限期归还、依法给予处分以及对不适用处分的人员依法予以处理三项措施。"
     scopeNote := "仅限第37条条文范围。" },
   art37ListedMeasures⟩

@[legal_model] def art37ListedMeasuresMapping :
    LegalModel.EnumerationMapping art37ListedMeasuresBinding :=
  { entries := [("责令限期归还", [.orderReturn]),
      ("依法给予处分", [.disciplinarySanction]),
      ("依法予以处理", [.statutoryHandling])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art38ListedMeasures : List LiabilityMeasure :=
  [.criticizeAndEducate, .orderRectification, .civilLiability, .publicSecurityPenalty]

@[legal_model] def art38ListedMeasuresBinding : LegalModel (List LiabilityMeasure) :=
  ⟨{ source := source2024Art38
     methods := [.literal]
     conclusion := "第38条明列批评教育、责令限期改正、民事责任及治安管理处罚四项责任措施。"
     scopeNote := "仅限第38条条文范围。" },
   art38ListedMeasures⟩

@[legal_model] def art38ListedMeasuresMapping :
    LegalModel.EnumerationMapping art38ListedMeasuresBinding :=
  { entries := [("给予批评教育", [.criticizeAndEducate]),
      ("责令限期改正", [.orderRectification]),
      ("承担相应的民事责任", [.civilLiability]),
      ("给予治安管理处罚", [.publicSecurityPenalty])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art39ListedMeasures : List LiabilityMeasure :=
  [.criticizeAndEducate, .stopConduct, .civilLiability, .publicSecurityPenalty]

@[legal_model] def art39ListedMeasuresBinding : LegalModel (List LiabilityMeasure) :=
  ⟨{ source := source2024Art39
     methods := [.literal]
     conclusion := "第39条明列批评教育、予以制止、民事责任及治安管理处罚四项责任措施。"
     scopeNote := "仅限第39条条文范围。" },
   art39ListedMeasures⟩

@[legal_model] def art39ListedMeasuresMapping :
    LegalModel.EnumerationMapping art39ListedMeasuresBinding :=
  { entries := [("给予批评教育", [.criticizeAndEducate]),
      ("予以制止", [.stopConduct]),
      ("承担相应的民事责任", [.civilLiability]),
      ("给予治安管理处罚", [.publicSecurityPenalty])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art41ListedMeasures : List LiabilityMeasure :=
  [.criminalLiability]

@[legal_model] def art41ListedMeasuresBinding : LegalModel (List LiabilityMeasure) :=
  ⟨{ source := source2024Art41
     methods := [.literal]
     conclusion := "第41条明列构成犯罪时依法追究刑事责任。"
     scopeNote := "仅限第41条条文范围。" },
   art41ListedMeasures⟩

@[legal_model] def art41ListedMeasuresMapping :
    LegalModel.EnumerationMapping art41ListedMeasuresBinding :=
  { entries := [("追究刑事责任", [.criminalLiability])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 共享动作概念适配：仅映射本专题法律责任措施的抽象行为类别，不等同于具体执法主体或处分权限。 -/
@[legal_model] def liabilityMeasureActionConcepts :
    LegalModel (LiabilityMeasure → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := source2024Art36
     methods := [.literal]
     conclusion := "将第36—39条及第41条的责任措施映射至跨专题抽象行为概念（惩戒/采取措施/承担责任）。"
     scopeNote := "仅表达抽象动作类别，不混淆行政管理措施、处分、民事责任、治安管理处罚与刑事责任的性质与管辖。"
     supporting := [
       ⟨source2024Art37, .relatedProvision, "第37条责令限期归还、处分及依法予以处理。"⟩,
       ⟨source2024Art38, .relatedProvision, "第38条批评教育、责令限期改正、民事责任及治安管理处罚。"⟩,
       ⟨source2024Art39, .relatedProvision, "第39条批评教育、予以制止、民事责任及治安管理处罚。"⟩,
       ⟨source2024Art41, .relatedProvision, "第41条依法追究刑事责任。"⟩] },
   fun
     | .criticizeAndEducate => [.discipline]
     | .orderRectification => [.takeMeasure]
     | .orderReturn => [.takeMeasure]
     | .stopConduct => [.takeMeasure]
     | .disciplinarySanction => [.discipline]
     | .statutoryHandling => [.takeMeasure]
     | .civilLiability => [.beResponsible]
     | .publicSecurityPenalty => [.discipline]
     | .criminalLiability => [.discipline]⟩

/-! ### 第36条：拒不开展国防教育活动 -/

/-- 第36条两阶梯责任判断。
1. 拒不开展国防教育活动 → 批评教育 + 责令限期改正；
2. 兼备拒不改正且造成恶劣影响，且责任人员属于适用处分范围 → 依法给予处分。
忠实反映原文：第36条未规定“不适用处分的人员，由有关主管部门依法予以处理”的兜底条款。 -/
@[legal_model] def art36Measures
    (refusesActivity refusesRectification causesAdverseImpact : Bool)
    (scope : PersonnelSanctionScope) : List LiabilityMeasure :=
  if !refusesActivity then []
  else
    let base : List LiabilityMeasure := [.criticizeAndEducate, .orderRectification]
    if refusesRectification && causesAdverseImpact && scope == .subjectToSanction then
      base ++ [.disciplinarySanction]
    else
      base

@[legal_model] def art36MeasuresBinding :
    LegalModel (Bool → Bool → Bool → PersonnelSanctionScope → List LiabilityMeasure) :=
  ⟨{ source := source2024Art36
     methods := [.literal]
     conclusion := "拒不开展国防教育活动触发批评教育并责令限期改正；须同时满足拒不改正与造成恶劣影响，方对适用处分的责任人员依法给予处分。"
     scopeNote := "严格按第36条原文建模，不为不适用处分的人员增设条文未明示的兜底处理。"
     externalFacts := ["主体是否属于第36条所列组织且负有相应国防教育义务。", "是否构成拒不改正及造成恶劣影响。", "责任人员是否依法适用处分。"] },
   art36Measures⟩

/-- 第36条基本措施（批评教育与责令限期改正）触发当且仅当存在拒不开展国防教育活动。 -/
theorem art36_base_iff (r nr ai : Bool) (scope : PersonnelSanctionScope) :
    (.criticizeAndEducate ∈ art36Measures r nr ai scope ∧
      .orderRectification ∈ art36Measures r nr ai scope) ↔ r = true := by
  cases r <;> cases nr <;> cases ai <;> cases scope <;> simp [art36Measures]

/-- 第36条加重处分触发当且仅当拒不开展、拒不改正、造成恶劣影响三项齐备且责任人员适用处分。 -/
theorem art36_sanction_iff (r nr ai : Bool) (scope : PersonnelSanctionScope) :
    .disciplinarySanction ∈ art36Measures r nr ai scope ↔
      r = true ∧ nr = true ∧ ai = true ∧ scope = .subjectToSanction := by
  cases r <;> cases nr <;> cases ai <;> cases scope <;> simp [art36Measures]

/-! ### 第37条：侵占、挪用、克扣经费或资助财产 -/

/-- 第37条责任判断：只要实施侵占、挪用或克扣之一，即责令限期归还，并按责任人员是否适用处分分流至处分或依法予以处理。 -/
@[legal_model] def art37Measures
    (misconduct : Option FundMisconduct) (scope : PersonnelSanctionScope) : List LiabilityMeasure :=
  match misconduct with
  | none => []
  | some _ =>
    match scope with
    | .subjectToSanction => [.orderReturn, .disciplinarySanction]
    | .notSubjectToSanction => [.orderReturn, .statutoryHandling]

@[legal_model] def art37MeasuresBinding :
    LegalModel (Option FundMisconduct → PersonnelSanctionScope → List LiabilityMeasure) :=
  ⟨{ source := source2024Art37
     methods := [.literal]
     conclusion := "侵占、挪用或克扣国防教育经费或资助财产的，责令限期归还，并依人员身份分别依法给予处分或由有关主管部门依法予以处理。"
     scopeNote := "无需先行拒不改正或造成恶劣影响；具体“依法予以处理”的方式须结合其他法律法规确定。"
     supporting := [⟨source2024Art30, .relatedProvision, "第30条确立不得侵占、挪用、克扣的禁止义务。"⟩]
     externalFacts := ["是否构成侵占、挪用或克扣及涉案经费或资助财产的定性。", "责任人员是否适用处分。"] },
   art37Measures⟩

/-- 第37条责令限期归还触发当且仅当存在三类违法行为之一。 -/
theorem art37_return_iff (m : Option FundMisconduct) (scope : PersonnelSanctionScope) :
    .orderReturn ∈ art37Measures m scope ↔ m.isSome = true := by
  cases m <;> cases scope <;> simp [art37Measures]

/-- 第37条两类人员分流互斥且完备：适用处分者触发处分，不适用处分者触发依法予以处理。 -/
theorem art37_personnel_branch_partition (m : FundMisconduct) :
    (.disciplinarySanction ∈ art37Measures (some m) .subjectToSanction ∧
      .statutoryHandling ∉ art37Measures (some m) .subjectToSanction) ∧
    (.statutoryHandling ∈ art37Measures (some m) .notSubjectToSanction ∧
      .disciplinarySanction ∉ art37Measures (some m) .notSubjectToSanction) := by
  cases m <;> simp [art37Measures]

/-- 第36条与第37条对“不适用处分的人员”的显性分歧定理（反隐藏冲突）：
对不适用处分的企业/社会组织人员，即便第36条全部加重要件（拒不开展、拒不改正、造成恶劣影响）齐备，
第36条既不触发处分亦未规定“依法予以处理”兜底；而第37条明确规定由有关主管部门“依法予以处理”。 -/
theorem art36_art37_non_sanctionable_asymmetry (m : FundMisconduct) :
    .disciplinarySanction ∉ art36Measures true true true .notSubjectToSanction ∧
    .statutoryHandling ∉ art36Measures true true true .notSubjectToSanction ∧
    .statutoryHandling ∈ art37Measures (some m) .notSubjectToSanction := by
  cases m <;> simp [art36Measures, art37Measures]

/-! ### 第38条与第39条：基地设施损毁与扰乱秩序/盗用名义的责任边界 -/

/-- 第38条责任判断：侵占、破坏国防教育基地设施或损毁展品、器材的，
批评教育并责令限期改正，直接触发相应民事责任；构成违反治安管理行为的，并予治安管理处罚。 -/
@[legal_model] def art38Measures
    (damagedFacilityOrExhibit : Bool) (violatesPublicSecurity : Bool) : List LiabilityMeasure :=
  if !damagedFacilityOrExhibit then []
  else
    let base : List LiabilityMeasure := [.criticizeAndEducate, .orderRectification, .civilLiability]
    if violatesPublicSecurity then base ++ [.publicSecurityPenalty] else base

@[legal_model] def art38MeasuresBinding :
    LegalModel (Bool → Bool → List LiabilityMeasure) :=
  ⟨{ source := source2024Art38
     methods := [.literal]
     conclusion := "侵占、破坏基地设施或损毁展品、器材的，触发批评教育、责令限期改正与相应民事责任；构成违反治安管理行为的另予治安管理处罚。"
     scopeNote := "条文对民事责任未单设“造成损害”前置从句（因破坏、损毁本身通常伴随财产损害），具体赔偿范围仍依民法典核定。"
     externalFacts := ["是否属于国防教育基地设施、展品或器材及侵占/破坏/损毁事实。", "是否构成违反治安管理行为。"] },
   art38Measures⟩

/-- 第39条责任判断：寻衅滋事扰乱秩序或盗用名义骗取钱财的，
批评教育并予以制止；仅在造成人身、财产或者其他损害时触发民事责任；构成违反治安管理行为的，并予治安管理处罚。 -/
@[legal_model] def art39Measures
    (disruptedOrDefrauded : Bool) (causedHarm : Bool) (violatesPublicSecurity : Bool) : List LiabilityMeasure :=
  if !disruptedOrDefrauded then []
  else
    let base : List LiabilityMeasure := [.criticizeAndEducate, .stopConduct]
    let withCivil := if causedHarm then base ++ [.civilLiability] else base
    if violatesPublicSecurity then withCivil ++ [.publicSecurityPenalty] else withCivil

@[legal_model] def art39MeasuresBinding :
    LegalModel (Bool → Bool → Bool → List LiabilityMeasure) :=
  ⟨{ source := source2024Art39
     methods := [.literal]
     conclusion := "寻衅滋事扰乱秩序或盗用名义骗取钱财的，触发批评教育并予以制止；造成人身、财产或者其他损害的承担民事责任；构成违反治安管理行为的给予治安管理处罚。"
     scopeNote := "与第38条不同，第39条行政处置为“予以制止”而非“责令限期改正”，且民事责任明文以造成损害为前提。"
     externalFacts := ["是否构成寻衅滋事扰乱秩序或盗用名义骗取钱财。", "是否造成人身、财产或者其他损害。", "是否构成违反治安管理行为。"] },
   art39Measures⟩

/-- 第38条民事责任与治安管理处罚的触发条件。 -/
theorem art38_measures_iff (dmg ps : Bool) :
    (.orderRectification ∈ art38Measures dmg ps ∧ .civilLiability ∈ art38Measures dmg ps ↔ dmg = true) ∧
    (.publicSecurityPenalty ∈ art38Measures dmg ps ↔ dmg = true ∧ ps = true) := by
  cases dmg <;> cases ps <;> simp [art38Measures]

/-- 第39条制止措施、损害前置的民事责任与治安管理处罚的触发条件。 -/
theorem art39_measures_iff (act harm ps : Bool) :
    (.stopConduct ∈ art39Measures act harm ps ↔ act = true) ∧
    (.civilLiability ∈ art39Measures act harm ps ↔ act = true ∧ harm = true) ∧
    (.publicSecurityPenalty ∈ art39Measures act harm ps ↔ act = true ∧ ps = true) := by
  cases act <;> cases harm <;> cases ps <;> simp [art39Measures]

/-! ### 第41条：刑事责任兜底 -/

/-- 第41条刑事责任判断：违反本法规定且构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art41CriminalLiability (violatesLaw constitutesCrime : Bool) : List LiabilityMeasure :=
  if violatesLaw && constitutesCrime then [.criminalLiability] else []

@[legal_model] def art41CriminalLiabilityBinding :
    LegalModel (Bool → Bool → List LiabilityMeasure) :=
  ⟨{ source := source2024Art41
     methods := [.literal]
     conclusion := "违反本法规定且构成犯罪的，依法追究刑事责任。"
     scopeNote := "具体罪名与量刑由刑法确定，本条仅作转致与衔接判断。"
     externalFacts := ["是否违反本法规定。", "是否达到刑法规定的犯罪构成要件。"] },
   art41CriminalLiability⟩

/-- 第41条刑事责任触发当且仅当违反本法规定且构成犯罪。 -/
theorem art41_criminal_iff (v c : Bool) :
    .criminalLiability ∈ art41CriminalLiability v c ↔ v = true ∧ c = true := by
  cases v <;> cases c <;> simp [art41CriminalLiability]

/-! ## 匿名回归样例（临界值、正例与反例） -/

-- 第12条 & 第42条：2024年9月21日（本法施行日）恰为2024年九月第三个星期六（全民国防教育日）；
-- 前一周六（9月14日，第二个星期六）与后一周六（9月28日，第四个星期六）均非全民国防教育日。
example :
    defenseEducationDay? 2024 = some { year := 2024, month := 9, day := 21 } ∧
    isDefenseEducationDay { year := 2024, month := 9, day := 21 } = some true ∧
    isDefenseEducationDay { year := 2024, month := 9, day := 14 } = some false ∧
    isDefenseEducationDay { year := 2024, month := 9, day := 28 } = some false ∧
    isDefenseEducationDay { year := 2024, month := 9, day := 31 } = none := by decide

-- 2025年九月第三个星期六为9月20日（9月1日为周一）；2026年为9月19日（9月1日为周二）。
example :
    defenseEducationDay? 2025 = some { year := 2025, month := 9, day := 20 } ∧
    defenseEducationDay? 2026 = some { year := 2026, month := 9, day := 19 } := by decide

-- 同一退役军人在施行前一日、施行日及次日的查询。施行前即使是教育日也保持未定。
example :
    baseFreeAdmissionRequired .established .veteran ⟨2024, 9, 20⟩ = .undetermined ∧
    baseFreeAdmissionRequired .established .veteran ⟨2024, 9, 21⟩ = .established ∧
    baseFreeAdmissionRequired .established .veteran ⟨2024, 9, 22⟩ = .established ∧
    isDefenseEducationDay ⟨2023, 9, 16⟩ = some true ∧
    baseFreeAdmissionRequired .established .generalPublic ⟨2023, 9, 16⟩ = .undetermined := by decide

-- 第27条第2款：2024年9月21日一般社会公众免费，次日（9月22日）一般社会公众不适用本款免费义务，
-- 但学生在9月22日仍享有免费开放待遇。
example :
    baseFreeAdmissionRequired .established .generalPublic { year := 2024, month := 9, day := 21 } = .established ∧
    baseFreeAdmissionRequired .established .generalPublic { year := 2024, month := 9, day := 22 } = .negated ∧
    baseFreeAdmissionRequired .established .student { year := 2024, month := 9, day := 22 } = .established := by decide

-- 第31条第1款与第4款：五项齐备且设区的市级会同同级军事机关可命名；缺一项（如经费保障未具备）则不得命名并触发原命名机关撤销。
example :
    let full : BaseQualification :=
      { clearTheme := .established, soundManagement := .established, adequateFacilities := .established,
        necessaryFunding := .established, significantSocialEffect := .established }
    let noFunding : BaseQualification := { full with necessaryFunding := .negated }
    canNameDefenseBase full .prefectureCity .established = .established ∧
    canNameDefenseBase full .county .established = .negated ∧
    canNameDefenseBase noFunding .prefectureCity .established = .negated ∧
    mustRevokeDefenseBase .established noFunding .established = .established ∧
    mustRevokeDefenseBase .established full .established = .negated := by decide

-- 第36条：仅拒不改正而未造成恶劣影响，或仅造成恶劣影响而未拒不改正，均不触发处分。
example :
    art36Measures true true false .subjectToSanction = [.criticizeAndEducate, .orderRectification] ∧
    art36Measures true false true .subjectToSanction = [.criticizeAndEducate, .orderRectification] ∧
    art36Measures true true true .subjectToSanction =
      [.criticizeAndEducate, .orderRectification, .disciplinarySanction] := by decide

-- 第38条与第39条：第39条未造成损害时不触发民事责任；第38条损毁设施器材直接触发民事责任。
example :
    art39Measures true false false = [.criticizeAndEducate, .stopConduct] ∧
    art39Measures true true false = [.criticizeAndEducate, .stopConduct, .civilLiability] ∧
    art38Measures true false = [.criticizeAndEducate, .orderRectification, .civilLiability] := by decide

end CnLaw.Semantics.Administrative.DefenseEducation.BasesAndLiability

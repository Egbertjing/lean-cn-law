import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.PublicServices.Identity

/-!
# 《中华人民共和国居民身份证法》申领、发放、查验及信息保护
2011年修正，2012-01-01起施行。第2、7、11条核一般申领和遗失，第3、12条核办证，
第15条区分查验与扣押，第19条核工作人员泄露信息。每次核同一人、同一事件。
https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/203777/index.html
事实冲突在对应输入记未定。否定单项条件只表示该项不成立。
-/

namespace CnLaw.Semantics.IdentityCard.Procedures
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Semantics.PublicServices.ResidentCard

@[legal_auxiliary "展开三值析取的确证条件，供各条证明共用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第一分量查一般申领义务，第二分量查自愿申领时的监护人代办要求。 -/
@[legal_model] def filing : LegalModel
    (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 2 "1" "居住在中华人民共和国境内的年满十六周岁的中国公民，应当依照本法的规定申请领取居民身份证；未满十六周岁的中国公民，可以依照本法的规定申请领取居民身份证。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2012-01-01"⟩ 7 "2" "未满十六周岁的公民，由监护人代为申请领取居民身份证。", .relatedProvision, "自愿申领的办理人。"⟩]
     conclusion := "年满含本数。未满时可自愿申领，一旦选择申领由监护人代办。"
     scopeNote := "限境内居住中国公民的一般首次申领，不判断定居登记等特殊情形。"
     externalFacts := ["主体范围、已满周岁、自愿申领意愿。"] },
   fun resident age willing =>
     match resident, age with
     | .established, some a =>
       match application a with
       | .required => (.established, .negated)
       | .voluntaryByGuardian => (.negated, willing)
     | _, _ => (.undetermined, .undetermined)⟩

theorem filing_routes (r w : FactStatus) (age : Option Nat) :
    ( (filing.expected r age w).1 = .established ↔
      r = .established ∧ ∃ a, age = some a ∧ 16 ≤ a ) ∧
    ( (filing.expected r age w).2 = .established ↔
      r = .established ∧ w = .established ∧ ∃ a, age = some a ∧ a < 16 ) ∧
    ( (filing.expected r age w).1 = .undetermined ↔ r ≠ .established ∨ age = none ) := by
  cases r <;> cases age <;> simp [filing, application]
  split <;> simp_all <;> omega

/-- 起点为经核定的年满十六周岁之日。 -/
@[legal_model] def filingEnd : LegalModel (Ymd → Option Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 7 "1" "公民应当自年满十六周岁之日起三个月内，向常住户口所在地的公安机关申请领取居民身份证。"
     methods := [.literal]
     conclusion := "按三个公历月求最后一日，内含末日。"
     assumptions := ["采用不计起日的对应日算法，无对应日取月末。"]
     scopeNote := "只算一般申领的原始末日，不判受理地点或假日顺延。" },
   fun start => start.addMonthsClamped? 3⟩

theorem filing_end_spec (d : Ymd) :
    (filingEnd.expected d = none ↔ d.valid = false) ∧
    (∀ e, filingEnd.expected d = some e →
      e.valid = true ∧ d.toOrdinal < e.toOrdinal ∧ e.day = min d.day (daysInMonth e.year e.month)) := by
  constructor
  · simp [filingEnd, Ymd.addMonthsClamped?]
  intro e h
  change d.addMonthsClamped? 3 = some e at h
  refine ⟨(addMonthsClamped?_valid h).2, ?_, ?_⟩
  · exact addMonthsClamped?_strict_gt (by decide : 1 ≤ 3) h
  · unfold Ymd.addMonthsClamped? at h
    split at h <;> cases h <;> rfl

/-- 以实际申请日比较，生日当天申请也未超过期限。更早的申请不在这一义务期间内。 -/
@[legal_model] def inWindow : LegalModel (Ymd → Ymd → FactStatus) :=
  ⟨{ source := filingEnd.reading.source
     methods := [.literal]
     conclusion := "年满之日起可办，末日仍在三个月内。"
     scopeNote := "限第七条第一款一般申请期间。日期无效或事件早于年满日不判逾期。" },
   fun start filed =>
     match filingEnd.expected start with
     | none => .undetermined
     | some last =>
       if filed.valid && start.toOrdinal ≤ filed.toOrdinal then
         if filed.toOrdinal ≤ last.toOrdinal then .established else .negated
       else .undetermined⟩

theorem window_limits (s f : Ymd) :
    (inWindow.expected s f = .established ↔
      f.valid = true ∧ s.toOrdinal ≤ f.toOrdinal ∧
      ∃ e, filingEnd.expected s = some e ∧ f.toOrdinal ≤ e.toOrdinal) ∧
    (inWindow.expected s f = .undetermined ↔
      s.valid = false ∨ f.valid = false ∨ f.toOrdinal < s.toOrdinal) := by
  have hv := (filing_end_spec s).1
  cases he : filingEnd.expected s <;> simp [inWindow, he] at * <;> grind

example : filingEnd.expected ⟨2023, 11, 30⟩ = some ⟨2024, 2, 29⟩ := by decide
example : filingEnd.expected ⟨2025, 2, 29⟩ = none := by decide

/-- 针对已持证公民，分别核对应补领及未满十六周岁可申请补领。 -/
@[legal_model] def loss : LegalModel (Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 11 "1" "居民身份证丢失的，应当申请补领。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2012-01-01"⟩ 11 "2" "未满十六周岁公民的居民身份证有前款情形的，可以申请换领、换发或者补领新证。", .relatedProvision, "未满十六周岁的特别规定。"⟩]
     conclusion := "丢失属于前款情形，未满十六周岁按可以补领处理。"
     scopeNote := "只查丢失，不推断其他换证事由或补领申请期限。"
     externalFacts := ["核定周岁、丢失事实。"] },
   fun a lost => if a < 16 then (.negated, lost) else (lost, .negated)⟩

theorem loss_routes (a : Nat) (l : FactStatus) :
    ((loss.expected a l).1 = .established ↔ 16 ≤ a ∧ l = .established) ∧
    ((loss.expected a l).2 = .established ↔ a < 16 ∧ l = .established) := by
  unfold loss
  dsimp
  split <;> grind

/-- 申请类别，分别为首次、换证、补证。 -/
@[legal_model, legal_non_action] inductive FileKind where
  | initial | renewal | replacement
  deriving DecidableEq

@[legal_model] def fingerprintFiles : LegalModel (List FileKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 3 "3" "申请领取、换领、补领"
     methods := [.literal]
     conclusion := "三种申请各自进入指纹登记范围。"
     scopeNote := "只列本款明确的办证类别。" },
   [.initial, .renewal, .replacement]⟩

@[legal_model] def fingerprintFilesMapping : LegalModel.EnumerationMapping fingerprintFiles :=
  { entries := [("申请领取", [.initial]), ("换领", [.renewal]), ("补领", [.replacement])] }

@[legal_model] def temporaryFiles : LegalModel (List FileKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 12 "2" "申请领取、换领、补领"
     methods := [.literal]
     conclusion := "三种申请各自进入临时证申请范围。"
     scopeNote := "只列本款明确的办证类别。" },
   [.initial, .renewal, .replacement]⟩

@[legal_model] def temporaryFilesMapping : LegalModel.EnumerationMapping temporaryFiles :=
  { entries := [("申请领取", [.initial]), ("换领", [.renewal]), ("补领", [.replacement])] }

/-- 核对公民本次办证是否存在应登记而未登记指纹的情形。 -/
@[legal_model] def missingPrint : LegalModel (FileKind → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 3 "3" "公民申请领取、换领、补领居民身份证，应当登记指纹信息。"
     methods := [.literal]
     conclusion := "三类申请均有登记要求，以未登记识别欠缺。"
     scopeNote := "只查登记事实，不判断采集困难的处理或责任。" },
   fun k registered => (FactStatus.ofBool (fingerprintFiles.expected.contains k)).and registered.not⟩

@[legal_model] def temporary : LegalModel (FileKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 12 "2" "公民在申请领取、换领、补领居民身份证期间，急需使用居民身份证的，可以申请领取临时居民身份证，公安机关应当按照规定及时予以办理。"
     methods := [.literal]
     conclusion := "在相应申请期间且急需使用才满足本款申请条件。"
     scopeNote := "限公民申请资格，不判发证或办理速度。" },
   fun k pending urgent => (FactStatus.ofBool (temporaryFiles.expected.contains k)).and
     (pending.and urgent)⟩

theorem fingerprint_omission (k : FileKind) (r : FactStatus) :
    (missingPrint.expected k r = .established ↔ r = .negated) ∧
    (missingPrint.expected k r = .undetermined ↔ r = .undetermined) := by
  cases k <;> cases r <;> decide

theorem temporary_iff (k : FileKind) (p u : FactStatus) :
    temporary.expected k p u = .established ↔ p = .established ∧ u = .established := by
  cases k <;> cases p <;> cases u <;> decide

/-- 单独检查延长天数的上限，零表示没有延长。 -/
@[legal_model] def withinCap : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 12 "1" "但延长的时间不得超过三十日。"
     methods := [.literal]
     conclusion := "三十日恰在允许上限，超出即不合此项。"
     scopeNote := "只查日数，不判地区条件、适当性或超限的法律后果。" },
   fun extra => match extra with
     | none => .undetermined
     | some n => if 30 < n then .negated else .established⟩

theorem cap_limits (extra : Option Nat) :
    (withinCap.expected extra = .negated ↔ ∃ n, extra = some n ∧ 30 < n) ∧
    (withinCap.expected extra = .undetermined ↔ extra = none) := by
  cases extra <;> simp [withinCap]
  split <;> simp_all

/-- 第12条第1款规定的发放期限为六十日加延长不超过三十日，按日计。已核定自提交登记表起算的日数。延长量未知时，仍能判断普通期限内及绝对上限外的情形。 -/
@[legal_model] def timely : LegalModel
    (Nat → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 12 "1" "公安机关应当自公民提交《居民身份证申领登记表》之日起六十日内发放居民身份证；交通不便的地区，办理时间可以适当延长，但延长的时间不得超过三十日。"
     methods := [.literal]
     conclusion := "内和不得超过均含本数。超出普通期限还要核对地区、适当性与实际延长量。"
     scopeNote := "只查公安机关发放时限。超限延长不能整体作为依据，不推定其中部分有效。"
     externalFacts := ["发放日数、实际延长日数（零表示未延长）、交通不便、延长适当性。"] },
   fun days extra difficult proper =>
     if days ≤ 60 then .established
     else if 60 + 30 < days then .negated
     else (difficult.and proper).and (match extra with
       | none => .undetermined
       | some n => if withinCap.expected (some n) = .negated then .undetermined else if days ≤ 60 + n then .established else .negated)⟩

theorem timely_iff (d n : Nat) (t p : FactStatus) :
    timely.expected d (some n) t p = .established ↔
      d ≤ 60 ∨ t = .established ∧ p = .established ∧ n ≤ 30 ∧ d ≤ 60 + n := by
  simp only [timely, withinCap]
  split
  · simp_all
  split
  · grind
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  split <;> try split
  all_goals grind

@[legal_auxiliary "三值合取遇到未知证据时，区分否定和未定"]
private theorem withUnknown (a b : FactStatus) :
    (a.and b).and .undetermined =
      if a = .negated ∨ b = .negated then .negated else .undetermined := by
  cases a <;> cases b <;> decide

theorem unknown_extension (d : Nat) (t p : FactStatus) :
    (timely.expected d none t p = .established ↔ d ≤ 60) ∧
    (timely.expected d none t p = .undetermined ↔
      60 < d ∧ d ≤ 90 ∧ t ≠ .negated ∧ p ≠ .negated) := by
  simp only [timely, withUnknown]
  split <;> grind

theorem extension_limits (d : Nat) :
    (timely.expected d (some 30) .established .established = .established ↔ d ≤ 90) ∧
    (timely.expected d (some 31) .established .established = .undetermined ↔
      60 < d ∧ d ≤ 90) := by
  rw [timely_iff]
  simp [timely, withinCap, FactStatus.established_and]
  split <;> try split
  all_goals grind

example : timely.expected 61 (some 0) .established .established = .negated := by decide
example : timely.expected 90 (some 29) .established .established = .negated := by decide

/-- 第四项不以重大活动为条件的五类交通场所。 -/
@[legal_model, legal_non_action] inductive Hub where
  | rail | coach | port | wharf | airport
  deriving DecidableEq

@[legal_model] def hubs : LegalModel (List Hub) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "1.4" "火车站、长途汽车站、港口、码头、机场"
     methods := [.literal]
     conclusion := "或者之前五类地点各自成立。"
     scopeNote := "仅列交通场所，不含另行规定的场所。" },
   [.rail, .coach, .port, .wharf, .airport]⟩

@[legal_model] def hubMapping : LegalModel.EnumerationMapping hubs :=
  { entries := [("火车站", [.rail]), ("长途汽车站", [.coach]), ("港口", [.port]),
                ("码头", [.wharf]), ("机场", [.airport])] }

@[legal_model] def venue : LegalModel
    ((Hub → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "1.4" "（四）在火车站、长途汽车站、港口、码头、机场或者在重大活动期间设区的市级人民政府规定的场所，需要查明有关人员身份的；"
     methods := [.literal]
     conclusion := "交通场所以外的路径要求重大活动期间与有权机关规定场所同时成立。"
     scopeNote := "只查场所，查明有关人员身份的必要性另核。"
     externalFacts := ["是否位于各场所、是否处于重大活动期间、是否为设区的市级人民政府规定的场所。"] },
   fun atHub event designated =>
     hubs.expected.foldr (fun h rest => (atHub h).or rest) (event.and designated)⟩

theorem venue_iff (h : Hub → FactStatus) (e g : FactStatus) :
    venue.expected h e g = .established ↔
      h .rail = .established ∨ h .coach = .established ∨ h .port = .established ∨
      h .wharf = .established ∨ h .airport = .established ∨ e = .established ∧ g = .established := by
  simp only [venue, hubs, List.foldr, either, FactStatus.and_eq_established_iff]

/-- 针对同一被查人核实。各项需要查明身份的对象范围随情形确定。 -/
@[legal_model] structure Grounds where
  suspect : FactStatus -- 本人有违法犯罪嫌疑
  control : FactStatus -- 依法现场管制且本人系有关人员
  emergency : FactStatus -- 严重危害社会治安突发事件且本人系现场有关人员
  atHub : Hub → FactStatus
  event : FactStatus
  designated : FactStatus
  related : FactStatus -- 第四项有关人员
  otherLaw : FactStatus -- 其他法律规定需要查明身份
  need : FactStatus -- 前四项中对该人的查明必要性

@[legal_model] def grounds : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "1" "遇有下列情形之一的"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "1.1" "（一）对有违法犯罪嫌疑的人员，需要查明身份的；", .relatedProvision, "嫌疑人员。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "1.2" "（二）依法实施现场管制时，需要查明有关人员身份的；", .relatedProvision, "管制。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "1.3" "（三）发生严重危害社会治安突发事件时，需要查明现场有关人员身份的；", .relatedProvision, "现场人员。"⟩,
       ⟨venue.reading.source, .relatedProvision, "场所和有关人员。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "1.5" "（五）法律规定需要查明身份的其他情形。", .relatedProvision, "另有法律依据。"⟩]
     conclusion := "前四项均须查明身份的必要性，第五项由其他法律规定该需要。"
     scopeNote := "只核事由，不以一般工作需要代替其他法律规定。" },
   fun x => x.otherLaw.or (x.need.and (x.suspect.or (x.control.or (x.emergency.or
     (x.related.and (venue.expected x.atHub x.event x.designated))))))⟩

theorem grounds_iff (x : Grounds) :
    grounds.expected x = .established ↔ x.otherLaw = .established ∨
      x.need = .established ∧ (x.suspect = .established ∨ x.control = .established ∨
      x.emergency = .established ∨ x.related = .established ∧
      venue.expected x.atHub x.event x.designated = .established) := by
  simp only [grounds, either, FactStatus.and_eq_established_iff]

@[legal_model] def inspection : LegalModel
    (FactStatus → FactStatus → FactStatus → Grounds → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "1" "人民警察依法执行职务，遇有下列情形之一的，经出示执法证件，可以查验居民身份证"
     methods := [.literal]
     supporting := [⟨grounds.reading.source, .relatedProvision, "查验事由。"⟩]
     conclusion := "人民警察须依法执行职务并先出示执法证件，且有法定事由。"
     scopeNote := "只查第一款许可，主体未确认不判其权限，不处理拒查。" },
   fun officer duty shownBefore x =>
     if officer = .established then duty.and (shownBefore.and (grounds.expected x))
     else .undetermined⟩

theorem inspection_iff (o d s : FactStatus) (x : Grounds) :
    inspection.expected o d s x = .established ↔
      o = .established ∧ d = .established ∧ s = .established ∧ grounds.expected x = .established := by
  cases o <;> simp [inspection, FactStatus.and_eq_established_iff]

@[legal_model] def seizureBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 15 "3" "任何组织或者个人不得扣押居民身份证。但是，公安机关依照《中华人民共和国刑事诉讼法》执行监视居住强制措施的情形除外。"
     methods := [.literal]
     conclusion := "例外须同时符合公安机关主体和依法执行监视居住措施。"
     scopeNote := "仅判本款禁令是否适用，例外本身不授予扣押权。" },
   fun security executing => (security.and executing).not⟩

theorem seizure_exception (a m : FactStatus) :
    (seizureBan.expected a m = .negated ↔ a = .established ∧ m = .established) ∧
    (seizureBan.expected a m = .established ↔ a = .negated ∨ m = .negated) := by
  cases a <;> cases m <;> decide

/-- 即便具备全部查验条件，未执行监视居住仍受扣押禁令约束。 -/
theorem inspection_without_seizure (a : FactStatus) (x : Grounds)
    (h : grounds.expected x = .established) :
    inspection.expected .established .established .established x = .established ∧
    seizureBan.expected a .negated = .established := by
  exact ⟨(inspection_iff ..).2 ⟨rfl, rfl, rfl, h⟩, (seizure_exception ..).2.2 (.inr rfl)⟩

/-- 第19条第1款工作人员路径。主体范围含开放的“等单位”，需外部核实。 -/
@[legal_model] structure Disclosure where
  coveredStaff : FactStatus
  onDuty : FactStatus -- 履职中获得
  inService : FactStatus -- 提供服务中获得
  cardData : FactStatus -- 居民身份证记载的公民个人信息
  leaked : FactStatus

@[legal_model] def breach : LegalModel (Disclosure → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 19 "1" "国家机关或者金融、电信、交通、教育、医疗等单位的工作人员泄露在履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息"
     methods := [.literal]
     conclusion := "履职和服务为择一来源，还须属于证载个人信息且发生泄露。"
     scopeNote := "只判工作人员的行为要件，不判单位行为或犯罪。" },
   fun x => if x.coveredStaff = .established then
     (x.onDuty.or x.inService).and (x.cardData.and x.leaked) else .undetermined⟩

theorem breach_iff (x : Disclosure) :
    breach.expected x = .established ↔ x.coveredStaff = .established ∧
      (x.onDuty = .established ∨ x.inService = .established) ∧
      x.cardData = .established ∧ x.leaked = .established := by
  simp only [breach]
  split <;> simp_all [either, FactStatus.and_eq_established_iff]

/-- 两分量分别表示追究刑责和适用本款非犯罪处罚的条件。 -/
@[legal_model] def liability : LegalModel (Disclosure → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 19 "1" "构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十日以上十五日以下拘留，并处五千元罚款，有违法所得的，没收违法所得。"
     methods := [.literal]
     supporting := [⟨breach.reading.source, .relatedProvision, "同款行为前提。"⟩]
     conclusion := "构罪与尚不构罪分流，犯罪未核实不能径入行政处罚。"
     scopeNote := "只判责任路径，不计算处罚、没收或认定犯罪。" },
   fun x crime => if x.coveredStaff = .established then
     ((breach.expected x).and crime, (breach.expected x).and crime.not)
     else (.undetermined, .undetermined)⟩

theorem liability_routes (x : Disclosure) (c : FactStatus) :
    ((liability.expected x c).1 = .established ↔
      breach.expected x = .established ∧ c = .established) ∧
    ((liability.expected x c).2 = .established ↔
      breach.expected x = .established ∧ c = .negated) := by
  cases c <;> by_cases h : x.coveredStaff = .established <;>
    simp [liability, breach, h, FactStatus.and_eq_established_iff, FactStatus.not]

theorem missing_classification (x : Disclosure) (c : FactStatus)
    (h : x.coveredStaff ≠ .established ∨
      breach.expected x = .established ∧ c = .undetermined) :
    liability.expected x c = (.undetermined, .undetermined) := by
  by_cases hs : x.coveredStaff = .established
  · obtain ⟨hb, rfl⟩ := h.resolve_left (fun hn => hn hs)
    simp [liability, hs, hb, FactStatus.not, FactStatus.established_and]
  · simp [liability, hs]

@[legal_model] def civil : LegalModel (Disclosure → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2012-01-01"⟩ 19 "3" "有前两款行为，对他人造成损害的，依法承担民事责任。"
     methods := [.literal, .systematic]
     supporting := [⟨breach.reading.source, .relatedProvision, "限第一款行为。"⟩]
     conclusion := "对他人造成损害另生民事责任，不以构罪为前提。"
     scopeNote := "只查工作人员路径，损害及因果关系外部核定。" },
   fun x causedHarm => if x.coveredStaff = .established then
     (breach.expected x).and causedHarm else .undetermined⟩

theorem civil_iff (x : Disclosure) (h : FactStatus) :
    civil.expected x h = .established ↔ breach.expected x = .established ∧ h = .established := by
  by_cases hs : x.coveredStaff = .established <;>
    simp [civil, breach, hs, FactStatus.and_eq_established_iff]

example : let x : Disclosure := ⟨.established, .negated, .established, .established, .established⟩
          liability.expected x .undetermined = (.undetermined, .undetermined) ∧
          civil.expected x .established = .established := by decide

-- 防止相同用语在申领、临时证、查验和责任条款之间错引，连同支持条款核对。
example :
    let readings := [filing.reading, filingEnd.reading, loss.reading,
      fingerprintFiles.reading, missingPrint.reading, temporaryFiles.reading,
      temporary.reading, withinCap.reading, timely.reading, hubs.reading, venue.reading, grounds.reading,
      inspection.reading, seizureBan.reading, breach.reading, liability.reading, civil.reading]
    (readings.flatMap fun r => r.source :: r.supporting.map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
      [(2,"1"), (7,"2"), (7,"1"), (11,"1"), (11,"2"),
       (3,"3"), (3,"3"), (12,"2"), (12,"2"), (12,"1"), (12,"1"),
       (15,"1.4"), (15,"1.4"), (15,"1"), (15,"1.1"), (15,"1.2"), (15,"1.3"),
       (15,"1.4"), (15,"1.5"), (15,"1"), (15,"1"), (15,"3"),
       (19,"1"), (19,"1"), (19,"1"), (19,"3"), (19,"1")] := by decide

end CnLaw.Semantics.IdentityCard.Procedures

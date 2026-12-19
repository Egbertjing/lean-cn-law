import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国出境入境管理法》外国人停留、居留与住宿登记
2012-06-30 通过，2013-07-01 施行。国家移民管理局公布的文本
https://www.nia.gov.cn/n741440/n741547/c1013311/content.html

第29、32条比较两种延期，再核第30、33条的申请、决定、有效期及变更，
最后核第34、39条的停留证件和住宿登记。一次核一件事，不推定许可或处罚。
日数为按适用口径核定的计数，提前量为负表示已过期。冲突或不明事实输入未定，
缺失计数用 none。所有地点、级别和机构身份均针对相应条款独立核定。
-/

namespace CnLaw.Semantics.EntryExit.StayAndResidence
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值前提未确证时保留未定"]
private def whenConfirmed (condition result : FactStatus) : FactStatus :=
  if condition = .established then result else .undetermined

@[legal_auxiliary "对可缺失的数值应用布尔测试，缺值保持未知"]
private def test? {α : Type} (x : Option α) (p : α → Bool) : FactStatus :=
  match x with
  | none => .undetermined
  | some v => .ofBool (p v)

@[legal_auxiliary "展开三值合取的确证条件"]
private theorem both (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "展开三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "把三值布尔提升还原为布尔命题"]
private theorem yes (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by
  cases v <;> decide

/-! ## 签证停留延期与居留延期 -/

@[legal_model] def extendVisa : LegalModel
    (FactStatus → Option Int → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 29, "2"⟩,
        "需要延长签证停留期限的，应当在签证注明的停留期限届满七日前向停留地县级以上地方人民政府公安机关出入境管理机构申请，按照要求提交申请事由的相关材料。"⟩
     methods := [.literal]
     conclusion := "以届满日倒推，按至少提前7日理解，等于该提前量也满足。申请还须投向法定机构并按要求提交材料。"
     scopeNote := "只核这三项申请要求。未确认适用对象时不作判断，不判逾期申请能否受理。"
     externalFacts := ["外国持证人需要延长签证停留期限、提前日数、停留地机构及级别、材料。"] },
   fun applies lead office materials =>
     whenConfirmed applies ((test? lead (fun d => decide (7 ≤ d))).and (office.and materials))⟩

@[legal_model] def renewResidence : LegalModel
    (FactStatus → Option Int → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 32, "1"⟩,
        "在中国境内居留的外国人申请延长居留期限的，应当在居留证件有效期限届满三十日前向居留地县级以上地方人民政府公安机关出入境管理机构提出申请，按照要求提交申请事由的相关材料。"⟩
     methods := [.literal]
     conclusion := "以届满日倒推，按至少提前30日理解，等于该提前量也满足。申请还须投向法定机构并按要求提交材料。"
     scopeNote := "只核这三项申请要求。未确认适用对象时不作判断，不判逾期申请能否受理。"
     externalFacts := ["境内居留外国人申请居留延期、提前日数、居留地机构及级别、材料。"] },
   fun applies lead office materials =>
     whenConfirmed applies ((test? lead (fun d => decide (30 ≤ d))).and (office.and materials))⟩

/-- 对同一提前量作两类申请的对照，不能把提前量当成机关办理时限。 -/
theorem extension_requirements (d : Int) (o m : FactStatus) :
    (extendVisa.expected .established (some d) o m = .established ↔
      7 ≤ d ∧ o = .established ∧ m = .established) ∧
    (renewResidence.expected .established (some d) o m = .established ↔
      30 ≤ d ∧ o = .established ∧ m = .established) := by
  simp [extendVisa, renewResidence, whenConfirmed, test?, both, yes]

theorem visa_only_band (d : Int) :
    (extendVisa.expected .established (some d) .established .established = .established ∧
     renewResidence.expected .established (some d) .established .established = .negated) ↔
      7 ≤ d ∧ d < 30 := by
  by_cases h : 7 ≤ d <;> by_cases k : 30 ≤ d <;>
    simp [extendVisa, renewResidence, whenConfirmed, test?, FactStatus.ofBool,
      FactStatus.and, h, k] <;> omega

theorem missing_lead (a : FactStatus) :
    extendVisa.expected a none .established .established = .undetermined ∧
    renewResidence.expected a none .established .established = .undetermined := by
  cases a <;> decide

@[legal_model] def extensionTotal : LegalModel
    (Option Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 29, "3"⟩,
        "延长签证停留期限，累计不得超过签证原注明的停留期限。"⟩
     methods := [.literal]
     conclusion := "既往延长日数与本次拟延长日数相加，原注日数本身仍在上限内。"
     scopeNote := "只核累计量，已超限时即使本次为零也无法恢复。"
     externalFacts := ["原注期限、已延长及拟延长日数。"] },
   fun original previous extra =>
     test? original (fun limit => decide (previous + extra ≤ limit))⟩

theorem cumulative_cap (n used extra : Nat) :
    (extensionTotal.expected (some n) used extra = .established ↔
      used ≤ n ∧ extra ≤ n - used) ∧
    extensionTotal.expected none used extra = .undetermined := by
  simp [extensionTotal, test?, yes]
  omega

/-! ## 首次申请与收件后的审查决定 -/

@[legal_model] def initialFiling : LegalModel
    (FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 30, "1"⟩,
        "外国人所持签证注明入境后需要办理居留证件的，应当自入境之日起三十日内，向拟居留地县级以上地方人民政府公安机关出入境管理机构申请办理外国人居留证件。"⟩
     methods := [.literal]
     conclusion := "签证注明须办理才核这一申请。三十日内含第三十日，另查拟居留地受理机构。"
     scopeNote := "未核实签证要求时不据此推断免办。"
     externalFacts := ["外国人签证注明的要求、入境起计日数、是否向规定地点和级别的机构申请。"] },
   fun required days office =>
     whenConfirmed required ((test? days (fun d => decide (d ≤ 30))).and office)⟩

theorem filing_window (d : Nat) (o : FactStatus) :
    initialFiling.expected .established (some d) o = .established ↔
      d ≤ 30 ∧ o = .established := by
  simp [initialFiling, whenConfirmed, test?, both, yes]

@[legal_model] def reviewDecision : LegalModel
    (FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 30, "2"⟩,
        "公安机关出入境管理机构应当自收到申请材料之日起十五日内进行审查并作出审查决定"⟩
     methods := [.literal]
     conclusion := "从收到材料起同时核审查与决定，两者可同日。倒序日数需复核，不据此断言及时或超期。"
     scopeNote := "只审查时间与顺序，不评签发结果。日数未核定不自行选定工作日历。"
     externalFacts := ["主管机构收到该申请材料、审查完成和决定各距收件的计期日数。"] },
   fun received review decision =>
     match review, decision with
     | some r, some d =>
       whenConfirmed received (if r ≤ d then .ofBool (decide (d ≤ 15)) else .undetermined)
     | _, _ => .undetermined⟩

theorem ordered_decision (r d : Nat) :
    (reviewDecision.expected .established (some r) (some d) = .established ↔
      r ≤ d ∧ d ≤ 15) ∧
    (reviewDecision.expected .established (some r) (some d) = .undetermined ↔ d < r) := by
  simp [reviewDecision, whenConfirmed, FactStatus.ofBool]
  split <;> split <;> simp_all <;> omega

theorem incomplete_record (a : FactStatus) (t : Option Nat) :
    initialFiling.expected a none .established = .undetermined ∧
    reviewDecision.expected a none t = .undetermined ∧
    reviewDecision.expected a t none = .undetermined := by
  cases a <;> cases t <;> simp [initialFiling, reviewDecision, whenConfirmed, test?, FactStatus.and]

/-! ## 居留证件有效期 -/

/-- 只按本款区分工作类与非工作类。 -/
@[legal_model, legal_non_action] inductive Category where
  | work | nonwork
  deriving DecidableEq

@[legal_model] def categories : LegalModel
    (List Category) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 30, "3"⟩,
        "外国人工作类居留证件的有效期最短为九十日，最长为五年；非工作类居留证件的有效期最短为一百八十日，最长为五年。"⟩
     methods := [.literal]
     conclusion := "按两类适用不同日数下限。"
     scopeNote := "不细分具体居留事由。"
     externalFacts := ["证件类别。"] },
   [.work, .nonwork]⟩

@[legal_model] def categoryTerms : LegalModel.EnumerationMapping categories where
  entries := [
    ("外国人工作类居留证件的有效期最短为九十日，最长为五年", [.work]),
    ("非工作类居留证件的有效期最短为一百八十日，最长为五年", [.nonwork])]

/-- 以核定的起算基准日和期间日数比较，五周年无对应日时取月末。 -/
@[legal_model] def residenceTerm : LegalModel (Option Category → Ymd → Nat → FactStatus) :=
  ⟨{ source := categories.reading.source
     methods := [.literal]
     conclusion := "最短与最长均含本数。两类共享公历五年的上限。"
     assumptions := ["以基准日到届满日的日差计量，五年按对应日、缺日取月末作计算约定。"]
     scopeNote := "只核期间长度。类别不明或日期无效时不作整体判断。"
     externalFacts := ["类别、计期基准日、拟定期间日数。"] },
   fun kind start days =>
     match kind, start.addYearsClamped? 5 with
     | some k, some last =>
       let minimum := match k with
         | .work => 90
         | .nonwork => 180
       .ofBool (decide (minimum ≤ days ∧ start.toOrdinal + days ≤ last.toOrdinal))
     | _, _ => .undetermined⟩

theorem term_bounds (s last : Ymd) (d : Nat) (h : s.addYearsClamped? 5 = some last) :
    (residenceTerm.expected (some .work) s d = .established ↔
      90 ≤ d ∧ s.toOrdinal + d ≤ last.toOrdinal) ∧
    (residenceTerm.expected (some .nonwork) s d = .established ↔
      180 ≤ d ∧ s.toOrdinal + d ≤ last.toOrdinal) := by
  simp [residenceTerm, h, yes]

theorem term_unresolved (k : Option Category) (s : Ymd) (d : Nat) :
    residenceTerm.expected none s d = .undetermined ∧
    (s.valid = false → residenceTerm.expected k s d = .undetermined) := by
  cases k <;> simp [residenceTerm, Ymd.addYearsClamped?] <;> intro h <;> simp [h]

-- 2024 年闰日起算至 2029 年 2 月 28 日恰为 1826 日。
example : residenceTerm.expected (some .work) ⟨2024, 2, 29⟩ 1826 = .established ∧
    residenceTerm.expected (some .work) ⟨2024, 2, 29⟩ 1827 = .negated ∧
    residenceTerm.expected (some .work) ⟨2025, 2, 29⟩ 100 = .undetermined := by decide

@[legal_model] def changeFiling : LegalModel
    (FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 33, "2"⟩,
        "外国人居留证件登记事项发生变更的，持证件人应当自登记事项发生变更之日起十日内向居留地县级以上地方人民政府公安机关出入境管理机构申请办理变更。"⟩
     methods := [.literal]
     conclusion := "持证人登记事项变更后重新计十日，含第十日，受理机构按居留地核对。"
     scopeNote := "登记事项范围另核，不从入境或原签发日起算。"
     externalFacts := ["持证人登记事项发生变更、变更起计日数、申请机构是否符合规定。"] },
   fun changed days office =>
     whenConfirmed changed ((test? days (fun d => decide (d ≤ 10))).and office)⟩

theorem change_window (d : Nat) (o a : FactStatus) :
    (changeFiling.expected .established (some d) o = .established ↔
      d ≤ 10 ∧ o = .established) ∧
    changeFiling.expected a none .established = .undetermined := by
  cases a <;> simp [changeFiling, whenConfirmed, test?, both, yes] <;> rfl

/-! ## 停留证件的办理事由与有效期 -/

@[legal_model] def stayDuty : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 34, "1"⟩,
        "免办签证入境的外国人需要超过免签期限在中国境内停留的，外国船员及其随行家属在中国境内停留需要离开港口所在城市，或者具有需要办理外国人停留证件其他情形的，应当按照规定办理外国人停留证件。"⟩
     methods := [.literal]
     conclusion := "免签入境还须需要超期停留，船员或随行家属还须需要离开港口所在城市。其他法定事由可独立触发。"
     scopeNote := "仅核境内外国人的办理义务，不预断签发。"
     externalFacts := ["适用主体、免签入境、需超过免签期、外国船员或其随行家属身份、需离开港口所在城市、其他事由。"] },
   fun subject exempt beyond crewOrFamily leaveCity other =>
     whenConfirmed subject (((exempt.and beyond).or (crewOrFamily.and leaveCity)).or other)⟩

theorem stay_grounds (e b c l x : FactStatus) :
    stayDuty.expected .established e b c l x = .established ↔
      ((e = .established ∧ b = .established) ∨
       (c = .established ∧ l = .established)) ∨ x = .established := by
  simp [stayDuty, whenConfirmed, either, both]

theorem other_ground_open (e c : FactStatus) :
    stayDuty.expected .established e .negated c .negated .undetermined = .undetermined := by
  cases e <;> cases c <;> decide

@[legal_model] def stayLimit : LegalModel
    (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 34, "2"⟩,
        "外国人停留证件的有效期最长为一百八十日。"⟩
     methods := [.literal]
     conclusion := "最长包含一百八十日。"
     scopeNote := "单独核停留证件上限，不由此推定存在最低期限。"
     externalFacts := ["证件有效期日数。"] },
   fun days => test? days (fun d => decide (d ≤ 180))⟩

theorem stay_ceiling (d : Nat) :
    stayLimit.expected (some d) = .established ↔ d ≤ 180 := by
  simp [stayLimit, test?, yes]

/-- 同一日数用于两种证件时，停留上限与非工作类居留下限只在 180 日相接。 -/
theorem shared_endpoint (s last : Ymd) (h : s.addYearsClamped? 5 = some last) (d : Nat) :
    (stayLimit.expected (some d) = .established ∧
      residenceTerm.expected (some .nonwork) s d = .established ↔
      d = 180 ∧ s.toOrdinal + d ≤ last.toOrdinal) ∧
    stayLimit.expected none = .undetermined := by
  rw [(term_bounds s last d h).2]
  simp [stayLimit, test?, yes]
  omega

/-! ## 旅馆与其他住所：同一入住事实按场所分流 -/

@[legal_model] def hotelDuties : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 39, "1"⟩,
        "外国人在中国境内旅馆住宿的，旅馆应当按照旅馆业治安管理的有关规定为其办理住宿登记，并向所在地公安机关报送外国人住宿登记信息。"⟩
     methods := [.literal]
     conclusion := "旅馆须同时依规登记并向所在地公安机关报送信息。"
     scopeNote := "只核旅馆的两项要求，不套用下一款时限。"
     externalFacts := ["境内外国人住宿、是否旅馆、旅馆是否依规登记、是否向所在地公安机关报送。"] },
   fun guest hotel registered reported =>
     whenConfirmed (guest.and hotel) (registered.and reported)⟩

theorem hotel_pair (r p : FactStatus) :
    hotelDuties.expected .established .established r p = .established ↔
      r = .established ∧ p = .established := by
  exact both r p

@[legal_model] def privateRegistration : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", 39, "2"⟩,
        "外国人在旅馆以外的其他住所居住或者住宿的，应当在入住后二十四小时内由本人或者留宿人，向居住地的公安机关办理登记。"⟩
     methods := [.literal]
     conclusion := "旅馆外本人或留宿人一方办理即可，须向居住地公安机关登记。入住后二十四小时内含届满时刻。"
     scopeNote := "同一次登记，以秒为单位，不把不足一小时的超时向下取整。"
     externalFacts := ["境内外国人居住或住宿、是否旅馆、办理人是否本人或留宿人、登记机关、距入住秒数。"] },
   fun guest hotel self host localPolice elapsed =>
     whenConfirmed (guest.and hotel.not)
       (((self.or host).and localPolice).and (test? elapsed (fun t => decide (t ≤ 24 * 60 * 60))))⟩

theorem registration_requirements (a b p : FactStatus) (t : Nat) :
    privateRegistration.expected .established .negated a b p (some t) = .established ↔
      ((a = .established ∨ b = .established) ∧ p = .established) ∧ t ≤ 86400 := by
  change ((a.or b).and p).and (.ofBool (decide (t ≤ 86400))) = .established ↔ _
  simp only [both, either, yes, decide_eq_true_eq]

theorem venue_unresolved (a b p : FactStatus) (t : Option Nat) :
    hotelDuties.expected .established .undetermined a b = .undetermined ∧
    privateRegistration.expected .established .undetermined a b p t = .undetermined ∧
    privateRegistration.expected .established .negated .established b .established none =
      .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

example : privateRegistration.expected .established .negated .negated .established
    .established (some 86400) = .established ∧
    privateRegistration.expected .established .negated .established .negated
    .established (some 86401) = .negated := by decide

/-- 主体或适用场景未获确认，即使其他条件齐备也不作肯定或否定判断。 -/
theorem outside_scope (a : FactStatus) (h : a ≠ .established) (t : Option Nat)
    (o m c l x : FactStatus) (lead : Option Int) :
    extendVisa.expected a lead o m = .undetermined ∧
    renewResidence.expected a lead o m = .undetermined ∧
    initialFiling.expected a t o = .undetermined ∧
    changeFiling.expected a t o = .undetermined ∧
    stayDuty.expected a o m c l x = .undetermined := by
  simp [extendVisa, renewResidence, initialFiling, changeFiling, stayDuty, whenConfirmed, h]

-- 区分同一事项的相邻条款，避免计算不变时错引法源。
example :
    extendVisa.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 29, "2"⟩ ∧
    renewResidence.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 32, "1"⟩ ∧
    extensionTotal.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 29, "3"⟩ ∧
    initialFiling.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 30, "1"⟩ ∧
    reviewDecision.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 30, "2"⟩ ∧
    categories.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 30, "3"⟩ ∧
    changeFiling.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 33, "2"⟩ ∧
    stayDuty.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 34, "1"⟩ ∧
    stayLimit.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 34, "2"⟩ ∧
    hotelDuties.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 39, "1"⟩ ∧
    privateRegistration.reading.source.provision = ⟨.registered "cn_04_058", "2013-07-01", 39, "2"⟩ := by
  decide

end CnLaw.Semantics.EntryExit.StayAndResidence

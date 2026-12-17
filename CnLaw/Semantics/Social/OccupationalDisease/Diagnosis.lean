import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国职业病防治法》诊断、调查、鉴定与疑似病人保护
2018-12-29 修正施行文本，第44、46、47、48、52、55条节录。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202509/t20250902_4189399.html

同一劳动者、同一次程序，逐个法定主体核查。事实未核定时保留三值。
期间只比较已依法折算的日数，不从自然日期推算。否定某项触发条件不授予相反权限。
-/

namespace CnLaw.Semantics.Social.OccupationalDisease.Diagnosis
open CnLaw CnLaw.Organization

/-- 同一家候选机构可以同时满足多个地点条件。 -/
@[legal_model, legal_non_action] inductive Place where
  | employer | registration | habitual
  deriving DecidableEq, Repr

@[legal_model] def places : LegalModel (List Place) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 44, "1"⟩,
        "用人单位所在地、本人户籍所在地或者经常居住地"⟩
     methods := [.literal]
     conclusion := "分别按用人单位、劳动者户籍和经常居住地定位。"
     scopeNote := "仅列地点，不认定机构资格。" },
   [.employer, .registration, .habitual]⟩

@[legal_model] def placeTerms : LegalModel.EnumerationMapping places :=
  { entries := [("用人单位所在地", [.employer]), ("本人户籍所在地", [.registration]),
                ("经常居住地", [.habitual])] }

@[legal_model] def venue : LegalModel (FactStatus → (Place → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 44, "1"⟩,
        "劳动者可以在用人单位所在地、本人户籍所在地或者经常居住地依法承担职业病诊断的医疗卫生机构进行职业病诊断。"⟩
     methods := [.literal]
     conclusion := "三地择一，均须是依法承担诊断的医疗卫生机构。"
     scopeNote := "只核选择地点与资格，不能据此确定鉴定管辖。"
     externalFacts := ["候选机构依法承担职业病诊断的资格及其与各地点的对应关系。"] },
   fun eligible atPlace =>
     eligible.and ((places.expected.map atPlace).foldr FactStatus.or .negated)⟩

theorem venue_iff (q : FactStatus) (p : Place → FactStatus) :
    venue.expected q p = .established ↔ q = .established ∧
      (p .employer = .established ∨ p .registration = .established ∨ p .habitual = .established) := by
  change q.and ((p .employer).or ((p .registration).or ((p .habitual).or .negated))) = _ ↔ _
  rw [FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  generalize p .employer = a
  generalize p .registration = b
  generalize p .habitual = c
  cases a <;> cases b <;> cases c <;> decide

/-- 第一项为应作肯定诊断的明文条件，第二项核实是否已有该义务而未作肯定诊断。
否定证据存在时不反推必须作否定诊断。 -/
@[legal_model] def diagnosis : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "2"⟩,
        "没有证据否定职业病危害因素与病人临床表现之间的必然联系的，应当诊断为职业病。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_015", "2018-12-29", 46, "1"⟩,
        "职业病诊断，应当综合分析下列因素："⟩, .relatedProvision, "综合分析义务独立存在。"⟩]
     conclusion := "须查清没有否定必然联系的证据。证据状态未知时不能推定没有。"
     scopeNote := "限职业病诊断，职业病危害因素与临床表现的必然联系由专业判断核查。"
     externalFacts := ["有无否定该必然联系的证据、是否已诊断为职业病。"] },
   fun contrary positive => (contrary.not, contrary.not.and positive.not)⟩

theorem diagnosis_outstanding (c p : FactStatus) :
    (diagnosis.expected c p).2 = .established ↔ c = .negated ∧ p = .negated := by
  cases c <;> cases p <;> decide

theorem unknown_evidence (p : FactStatus) :
    (diagnosis.expected .undetermined p).1 = .undetermined ∧
    (diagnosis.expected .undetermined p).2 ≠ .established := by
  cases p <;> decide

/-- 诊断证明书的签署和机构手续独立核查。 -/
@[legal_model] def certificate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "3"⟩,
        "职业病诊断证明书应当由参与诊断的取得职业病诊断资格的执业医师签署，并经承担职业病诊断的医疗卫生机构审核盖章。"⟩
     methods := [.literal]
     conclusion := "签署执业医师须参与诊断且取得诊断资格，承担机构还须审核、盖章。"
     scopeNote := "只核所查执业医师和承担机构的手续，不判断签署人数或实体结论。"
     externalFacts := ["同一执业医师的参与、资格、签署和承担机构的审核、盖章。"] },
   fun joined qualified signed reviewed sealedDoc =>
     (joined.and qualified).and (signed.and (reviewed.and sealedDoc))⟩

theorem certificate_iff (j q s r stamp : FactStatus) :
    certificate.expected j q s r stamp = .established ↔
      (j = .established ∧ q = .established) ∧ s = .established ∧
      r = .established ∧ stamp = .established := by
  simp only [certificate, FactStatus.and_eq_established_iff]

/-- 比较已核定的计入日数与含本数的上限，未能核定时不作逾期判断。 -/
@[legal_auxiliary "两个程序共用的可选自然数上限比较"] def withinDays
    (limit : Nat) (days : Option Nat) : FactStatus :=
  match days with
  | none => .undetermined
  | some n => .ofBool (decide (n ≤ limit))

/-- 第一项是需要了解危害因素时可自行调查，第二项是向卫生行政部门提出后
该部门的组织义务，第三项是该义务已触发且已组织的调查符合时限。 -/
@[legal_model] def siteInquiry :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 47, "2"⟩,
        "职业病诊断、鉴定机构需要了解工作场所职业病危害因素情况时，可以对工作场所进行现场调查，也可以向卫生行政部门提出，卫生行政部门应当在十日内组织现场调查。"⟩
     methods := [.literal]
     conclusion := "自行调查可选。需要了解情况并向部门提出才触发其组织义务，十日内含本数。"
     scopeNote := "限职业病诊断、鉴定机构及相应卫生行政部门。核组织时间，不核完成时间。"
     externalFacts := ["了解工作场所危害因素的需要、是否已向部门提出、从提出至组织依法计入的日数。"] },
   fun need requested days =>
     let duty := need.and requested
     (need, duty, duty.and (withinDays 10 days))⟩

theorem organization_iff (n r : FactStatus) (d : Option Nat) :
    (siteInquiry.expected n r d).2.1 = .established ↔ n = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff n r

/-- 同一批资料可能先已提供并被质疑，后来单位解散。两条路径不互斥。 -/
@[legal_model] def referral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 48, "2"⟩,
        "劳动者对用人单位提供的工作场所职业病危害因素检测结果等资料有异议，或者因劳动者的用人单位解散、破产，无用人单位提供上述资料的，诊断、鉴定机构应当提请卫生行政部门进行调查，卫生行政部门应当自接到申请之日起三十日内对存在异议的资料或者工作场所职业病危害因素情况作出判定"⟩
     methods := [.literal]
     conclusion := "劳动者对已提供资料有异议即须提请。另一路要求因解散或破产而无单位提供。接到申请后判定的三十日上限含本数。"
     scopeNote := "只核诊断、鉴定机构的提请义务和卫生行政部门收到相应申请后的判定义务。"
     externalFacts := ["劳动者对所供检测结果等资料有异议、分别因解散、破产无单位提供、部门收到该项申请、自收到至判定依法计入的日数。"] },
   fun disputed dissolution bankruptcy received days =>
     (disputed.or (dissolution.or bankruptcy), received, received.and (withinDays 30 days))⟩

theorem referral_iff (o d b r : FactStatus) (days : Option Nat) :
    (referral.expected o d b r days).1 = .established ↔
      o = .established ∨ d = .established ∨ b = .established := by
  change o.or (d.or b) = _ ↔ _
  cases o <;> cases d <;> cases b <;> decide

theorem disputed_before_receipt (d b : FactStatus) (days : Option Nat) :
    referral.expected .established d b .negated days = (.established, .negated, .negated) := by
  cases d <;> cases b <;> rfl

/-- 因解散而无人提供资料触发调查，不能替代对否定证据的独立核定。 -/
theorem referral_not_diagnosis (r p : FactStatus) (days : Option Nat) :
    (referral.expected .negated .established .negated r days).1 = .established ∧
    (diagnosis.expected .undetermined p).1 = .undetermined ∧
    (diagnosis.expected .negated p).1 = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 两项均已触发时，同一个计入日数分别对照两种行为的上限。 -/
theorem distinct_limits (o d b : FactStatus) (n : Nat) :
    ((siteInquiry.expected .established .established (some n)).2.2 = .established ↔ n ≤ 10) ∧
    ((referral.expected o d b .established (some n)).2.2 = .established ↔ n ≤ 30) := by
  by_cases h : n ≤ 10 <;> by_cases k : n ≤ 30 <;>
    simp [siteInquiry, referral, withinDays, h, k, FactStatus.ofBool, FactStatus.established_and]

theorem missing_days (o d b : FactStatus) :
    (siteInquiry.expected .established .established none).2 = (.established, .undetermined) ∧
    (referral.expected o d b .established none).2 = (.established, .undetermined) := by
  exact ⟨rfl, rfl⟩

example : [9, 10, 11].map (fun n =>
    (siteInquiry.expected .established .established (some n)).2.2) =
    [.established, .established, .negated] := by decide

example : [29, 30, 31].map (fun n =>
    (referral.expected .established .negated .negated .established (some n)).2.2) =
    [.established, .established, .negated] := by decide

/-- 首次申请的地域与组织鉴定的层级分别核对。申请资格本身不能替代实际申请。 -/
@[legal_model] def firstReview :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "1"⟩,
        "当事人对职业病诊断有异议的，可以向作出诊断的医疗卫生机构所在地地方人民政府卫生行政部门申请鉴定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_015", "2018-12-29", 52, "2"⟩,
        "职业病诊断争议由设区的市级以上地方人民政府卫生行政部门根据当事人的申请，组织职业病诊断鉴定委员会进行鉴定。"⟩, .relatedProvision, "组织鉴定须根据申请，组织部门另有层级要求。"⟩]
     conclusion := "诊断异议的申请指向诊断机构所在地，组织鉴定另核实际申请及设区的市级以上层级。"
     scopeNote := "分别核申请地域条件和当地卫生行政部门组织委员会的条件。未判断受理、移送或期限。"
     externalFacts := ["当事人的诊断异议、部门是否在诊断机构所在地、实际申请、当地部门层级。"] },
   fun objection localDept applied level =>
     let route := objection.and localDept
     (route, route.and (applied.and level))⟩

theorem organize_review_iff (o l a h : FactStatus) :
    (firstReview.expected o l a h).2 = .established ↔
      (o = .established ∧ l = .established) ∧ a = .established ∧ h = .established := by
  simp only [firstReview, FactStatus.and_eq_established_iff]

theorem objection_alone (level : FactStatus) :
    firstReview.expected .established .established .negated level = (.established, .negated) := by
  cases level <;> rfl

/-- 按各类行政区核查拟申请再鉴定的去向，允许同时核查多个去向。 -/
@[legal_model, legal_non_action] inductive Region where
  | province | autonomousRegion | municipality
  deriving DecidableEq, Repr

@[legal_model] def regions : LegalModel (List Region) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "3"⟩,
        "省、自治区、直辖市"⟩
     methods := [.literal]
     conclusion := "三类省级行政区分别列出。"
     scopeNote := "只列行政区类别，不登记具体机关。" },
   [.province, .autonomousRegion, .municipality]⟩

@[legal_model] def regionTerms : LegalModel.EnumerationMapping regions :=
  { entries := [("省", [.province]), ("自治区", [.autonomousRegion]), ("直辖市", [.municipality])] }

/-- 不服针对所查结论。若结论本身不存在而称不服，保留未决。 -/
@[legal_model] def furtherReview :
    LegalModel (FactStatus → FactStatus → FactStatus → (Region → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "3"⟩,
        "当事人对设区的市级职业病诊断鉴定委员会的鉴定结论不服的，可以向省、自治区、直辖市人民政府卫生行政部门申请再鉴定。"⟩
     methods := [.literal]
     conclusion := "不服的对象须为设区的市级委员会的鉴定结论，再鉴定向所列省级卫生行政部门申请。"
     scopeNote := "只核再鉴定对象与去向，不由诊断异议推定不服鉴定。不核期间及最终性。"
     externalFacts := ["是否已有鉴定结论、是否为设区的市级委员会所作、当事人是否不服、拟投递的卫生行政部门中是否有属于相应省级类别者。"] },
   fun result municipal opposed target =>
     if result = .negated then
       if opposed = .negated ∧ municipal = .negated then .negated else .undetermined
     else (result.and municipal).and
       (opposed.and ((regions.expected.map target).foldr FactStatus.or .negated))⟩

theorem no_leap (target : Region → FactStatus) :
    furtherReview.expected .negated .negated .negated target = .negated ∧
    furtherReview.expected .negated .negated .established target = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem municipal_required (m o : FactStatus) (t : Region → FactStatus) :
    furtherReview.expected .established m o t = .established ↔
      m = .established ∧ o = .established ∧
      (t .province = .established ∨ t .autonomousRegion = .established ∨
       t .municipality = .established) := by
  change (FactStatus.established.and m).and
    (o.and ((t .province).or ((t .autonomousRegion).or ((t .municipality).or .negated)))) = _ ↔ _
  simp only [FactStatus.established_and, FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  generalize t .province = a
  generalize t .autonomousRegion = b
  generalize t .municipality = c
  cases a <;> cases b <;> cases c <;> decide

/-- 疑似病人的保护期。两种期间可以重叠。 -/
@[legal_model, legal_non_action] inductive Period where
  | diagnosis | observation
  deriving DecidableEq, Repr

@[legal_model] def periods : LegalModel (List Period) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 55, "2"⟩,
        "诊断或者医学观察期间"⟩
     methods := [.literal]
     conclusion := "任一期间均纳入保护。"
     scopeNote := "仅指疑似职业病病人。" },
   [.diagnosis, .observation]⟩

@[legal_model] def periodTerms : LegalModel.EnumerationMapping periods :=
  { entries := [("诊断", [.diagnosis]), ("医学观察", [.observation])] }

/-- 分别输出禁令触发和用人单位所涉解除或终止行为命中禁令的状态。 -/
@[legal_model] def protection :
    LegalModel (FactStatus → (Period → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 55, "2"⟩,
        "在疑似职业病病人诊断或者医学观察期间，不得解除或者终止与其订立的劳动合同。"⟩
     methods := [.literal]
     conclusion := "疑似病人在诊断或医学观察期间均受保护，解除与终止分别足以触及禁令。"
     scopeNote := "限与该病人订约的用人单位。未触发不表示其他条文允许解约。"
     externalFacts := ["疑似身份、各期间、用人单位解除或终止该劳动合同的事实。"] },
   fun suspected active rescind terminate =>
     let bar := suspected.and ((periods.expected.map active).foldr FactStatus.or .negated)
     (bar, bar.and (rescind.or terminate))⟩

theorem bar_iff (s : FactStatus) (p : Period → FactStatus) (r t : FactStatus) :
    (protection.expected s p r t).1 = .established ↔ s = .established ∧
      (p .diagnosis = .established ∨ p .observation = .established) := by
  change s.and ((p .diagnosis).or ((p .observation).or .negated)) = _ ↔ _
  rw [FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  generalize p .diagnosis = a
  generalize p .observation = b
  cases a <;> cases b <;> decide

theorem prohibited_acts (s : FactStatus) (p : Period → FactStatus) (r t : FactStatus) :
    (protection.expected s p r t).2 = .established ↔
      (s = .established ∧ (p .diagnosis = .established ∨ p .observation = .established)) ∧
      (r = .established ∨ t = .established) := by
  change (protection.expected s p r t).1.and (r.or t) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, bar_iff]
  apply and_congr_right
  intro _
  cases r <;> cases t <;> decide

-- 同一条款有多处节录，分别锁定主引和辅引的条款定位，防止相邻条号误植。
example :
    [places.reading.source, venue.reading.source, diagnosis.reading.source,
     certificate.reading.source, siteInquiry.reading.source, referral.reading.source,
     firstReview.reading.source, regions.reading.source, furtherReview.reading.source,
     periods.reading.source, protection.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(44,"1"), (44,"1"), (46,"2"), (46,"3"), (47,"2"), (48,"2"),
     (52,"1"), (52,"3"), (52,"3"), (55,"2"), (55,"2")] := by decide

example :
    (diagnosis.reading.supporting ++ firstReview.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(46,"1"), (52,"2")] := by decide

end CnLaw.Semantics.Social.OccupationalDisease.Diagnosis

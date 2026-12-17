import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海事诉讼特别程序法》船舶扣押与拍卖申请
1999-12-25 通过，2000-07-01 施行。https://www.sh.msa.gov.cn/flfg/88248.jhtml
第23、24条先查光船承租人责任路径和再扣限制，第28、18条核期限与解除，
第29、30条核申请和复议。限同一海事请求人、同一请求，每次锁定一艘目标船。
三值事实由外部核定，否定仅排除所查条件。日序按法定期间折算，末日尚可办理。
-/

namespace CnLaw.Semantics.Maritime.ShipArrest
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的肯定条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的肯定条件"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

-- 第23条
/-- 当事船舶。责任主体在实施时可能已经买下原船。 -/
@[legal_model] def original : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 23, "1.2"⟩,
       "（二）船舶的光船承租人对海事请求负有责任，并且在实施扣押时是该船的光船承租人或者所有人；"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_09_005", "2000-07-01", 23, "1"⟩,
       "有下列情形之一的，海事法院可以扣押当事船舶："⟩, .relatedProvision, "各项择一，法院可以扣押当事船舶。"⟩]
     conclusion := "同一光船承租人须负有责任，实施扣押时两种身份具一即可。"
     scopeNote := "只检验当事船舶的第二项事由，不排除其他项。"
     externalFacts := ["光船承租人的责任、实施时仍光租该船、实施时已拥有该船。"] },
   fun liable charter owner => liable.and (charter.or owner)⟩

/-- 其他船舶。只看同一责任光船承租人，不合并其他责任人的资产。 -/
@[legal_model] def other : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 23, "2"⟩,
       "海事法院可以扣押对海事请求负有责任的船舶所有人、光船承租人、定期租船人或者航次租船人在实施扣押时所有的其他船舶，但与船舶所有权或者占有有关的请求除外。"⟩
     methods := [.literal]
     conclusion := "光船承租人须负有责任且实施时拥有目标船，所有权或占有例外按请求内容判断。"
     scopeNote := "仅本款光船承租人路径。仅租用另一船不构成所有。"
     externalFacts := ["责任、实施时所有权、请求是否涉及船舶所有权或占有。"] },
   fun liable owner titleOrPossession => (liable.and owner).and titleOrPossession.not⟩

/-- 对所选路径的事由再核目标船用途。 -/
@[legal_model] def eligible : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 23, "3"⟩,
       "从事军事、政府公务的船舶不得被扣押。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨original.reading.source, .relatedProvision, "当事船舶事由。"⟩,
                    ⟨other.reading.source, .relatedProvision, "其他船舶事由。"⟩]
     conclusion := "两类船舶均须排除军事和政府公务用途。"
     scopeNote := "核本条路径，未判请求种类及申请程序。"
     externalFacts := ["所选路径事由、目标船从事军事、政府公务的事实。"] },
   fun ground military publicDuty => ground.and (military.or publicDuty).not⟩

theorem original_iff (l c o m g : FactStatus) :
    eligible.expected (original.expected l c o) m g = .established ↔
      (l = .established ∧ (c = .established ∨ o = .established)) ∧
      m = .negated ∧ g = .negated := by
  simp only [eligible, original, FactStatus.and_eq_established_iff, either, negative,
    FactStatus.or_eq_negated_iff]

theorem other_iff (l o t m g : FactStatus) :
    eligible.expected (other.expected l o t) m g = .established ↔
      ((l = .established ∧ o = .established) ∧ t = .negated) ∧
      m = .negated ∧ g = .negated := by
  simp only [eligible, other, FactStatus.and_eq_established_iff, negative,
    FactStatus.or_eq_negated_iff]

theorem public_use_blocks (x y : FactStatus) :
    eligible.expected x .established y = .negated ∧
    eligible.expected x y .established = .negated := by
  cases x <;> cases y <;> decide

-- 第24条
/-- 同一请求再次申请。第三项将合理同意和无法阻止分别采证。 -/
@[legal_model] structure History where
  arrestedBefore : FactStatus
  sufficientSecurity : FactStatus
  riskOfNonperformance : FactStatus
  reasonableConsentToRelease : FactStatus
  reasonableConsentToReturn : FactStatus
  cannotPreventRelease : FactStatus
  cannotPreventReturn : FactStatus

/-- 第24条按项区分例外事由，第三项内部再分两种对象与两种原因。 -/
@[legal_model, legal_non_action] inductive ExceptionGround where
  | insufficient
  | risk
  | releaseOrReturn
  deriving DecidableEq, Repr

@[legal_model] def insufficiency : LegalModel (List ExceptionGround) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 24, "1.1"⟩,
       "（一）被请求人未提供充分的担保；"⟩
     methods := [.literal]
     conclusion := "充分性不足，不限于完全未提供。"
     scopeNote := "仅识别第1项例外类别，具体事实另核。" },
   [.insufficient]⟩

@[legal_model] def insufficiencyTerms : LegalModel.EnumerationMapping insufficiency :=
  { entries := [("被请求人未提供充分的担保", [.insufficient])] }

@[legal_model] def performance : LegalModel (List ExceptionGround) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 24, "1.2"⟩,
       "（二）担保人有可能不能全部或者部分履行担保义务；"⟩
     methods := [.literal]
     conclusion := "全部或部分不履行的可能均计入。"
     scopeNote := "仅识别第2项例外类别，具体事实另核。" },
   [.risk]⟩

@[legal_model] def performanceTerms : LegalModel.EnumerationMapping performance :=
  { entries := [("担保人有可能不能全部或者部分履行担保义务", [.risk])] }

@[legal_model] def discharge : LegalModel (List ExceptionGround) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 24, "1.3"⟩,
       "（三）海事请求人因合理的原因同意释放被扣押的船舶或者返还已提供的担保；或者不能通过合理措施阻止释放被扣押的船舶或者返还已提供的担保。"⟩
     methods := [.literal]
     conclusion := "有合理原因同意或无法合理阻止，均及于放船与返还担保。"
     scopeNote := "仅识别第3项例外类别，具体事实另核。" },
   [.releaseOrReturn]⟩

@[legal_model] def dischargeTerms : LegalModel.EnumerationMapping discharge :=
  { entries := [("海事请求人因合理的原因同意释放被扣押的船舶或者返还已提供的担保；或者不能通过合理措施阻止释放被扣押的船舶或者返还已提供的担保", [.releaseOrReturn])]
    termsPresent := by decide +kernel }

@[legal_model] def exceptionFact (h : History) : ExceptionGround → FactStatus
  | .insufficient => h.sufficientSecurity.not
  | .risk => h.riskOfNonperformance
  | .releaseOrReturn => h.reasonableConsentToRelease.or (h.reasonableConsentToReturn.or
      (h.cannotPreventRelease.or h.cannotPreventReturn))

@[legal_model] def barred : LegalModel (History → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 24, "1"⟩,
       "海事请求人不得因同一海事请求申请扣押已被扣押过的船舶，但有下列情形之一的除外："⟩
     methods := [.literal]
     supporting := [⟨insufficiency.reading.source, .relatedProvision, "不足额或其他不充分情形。"⟩,
                    ⟨performance.reading.source, .relatedProvision, "全部或部分履行有风险即足。"⟩,
                    ⟨discharge.reading.source, .relatedProvision, "释放船舶和返还担保各有两条路径。"⟩]
     conclusion := "曾扣押且无任何例外才确认禁止申请。"
     scopeNote := "固定同一请求人和请求。解除申请限制不产生扣船许可。"
     externalFacts := ["既往扣押、担保充分性、担保人履行风险、同意理由及合理措施能否阻止。"] },
   fun h => h.arrestedBefore.and
     ((insufficiency.expected ++ performance.expected ++ discharge.expected).foldr
       (fun ground rest => (exceptionFact h ground).or rest) .negated).not⟩

@[legal_auxiliary "三值否定的否定条件"]
private theorem not_neg (a : FactStatus) : a.not = .negated ↔ a = .established := by
  cases a <;> decide

theorem barred_iff (h : History) :
    barred.expected h = .established ↔ h.arrestedBefore = .established ∧
      h.sufficientSecurity = .established ∧ h.riskOfNonperformance = .negated ∧
      h.reasonableConsentToRelease = .negated ∧ h.reasonableConsentToReturn = .negated ∧
      h.cannotPreventRelease = .negated ∧ h.cannotPreventReturn = .negated := by
  simp [barred, insufficiency, performance, discharge, exceptionFact,
    FactStatus.and_eq_established_iff, negative, not_neg, FactStatus.or_eq_negated_iff]

/-- 仅有部分不能履行的可能也可排除禁止，仍不能扣押政府公务船。 -/
theorem risk_not_permission (h : History) (x m : FactStatus) :
    barred.expected { h with riskOfNonperformance := .established } = .negated ∧
    eligible.expected x m .established = .negated := by
  refine ⟨?_, (public_use_blocks x m).2⟩
  rcases h with ⟨a,b,c,d,e,f,g⟩
  cases a <;> cases b <;> rfl

example : barred.expected ⟨.established, .established, .negated, .negated,
    .negated, .negated, .undetermined⟩ = .undetermined := by decide

-- 第28条
/-- 从扣押起算的法定日序，0 表示尚未进入首日。 -/
@[legal_model] def pastLimit : LegalModel (Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 28, "1"⟩,
       "海事请求保全扣押船舶的期限为三十日。"⟩
     methods := [.literal]
     conclusion := "超过第三十日才越过一般期限。"
     scopeNote := "只比较日序，不推断实际届满或能否拍卖。"
     externalFacts := ["按起算和顺延规则核定的日序。"] },
   fun d => if d > 30 then .established else .negated⟩

/-- 对已经查实的起诉或仲裁申请，计算是否及时，供填入对应程序事实。
未查明有没有申请时保留未定，不能用零代指没有申请。 -/
@[legal_model] def inTime : LegalModel (Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 28, "2"⟩,
       "海事请求人在三十日内提起诉讼或者申请仲裁以及在诉讼或者仲裁过程中申请扣押船舶的，扣押船舶不受前款规定期限的限制。"⟩
     methods := [.literal]
     supporting := [⟨pastLimit.reading.source, .relatedProvision, "同一起算和折算口径。"⟩]
     conclusion := "三十日内含末日，超过末日才启动不能满足限内启动条件。"
     scopeNote := "限已查明在扣押当日或之后启动的本案程序。"
     externalFacts := ["起诉或申请仲裁相对于扣押的法定日序。"] },
   fun filingDay => (pastLimit.expected filingDay).not⟩

/-- 前两项按截至核查时三十日内的启动事实填写，后两项回看申请扣押时。 -/
@[legal_model] structure Proceedings where
  timelySuit : FactStatus
  timelyArbitration : FactStatus
  duringSuit : FactStatus
  duringArbitration : FactStatus

@[legal_model] def unlimited : LegalModel (Proceedings → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 28, "2"⟩,
       "海事请求人在三十日内提起诉讼或者申请仲裁以及在诉讼或者仲裁过程中申请扣押船舶的，扣押船舶不受前款规定期限的限制。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨pastLimit.reading.source, .relatedProvision, "仅排除前款限制。"⟩]
     conclusion := "限内起诉或申请仲裁与程序中申请扣押分列，任一路径均排除三十日限制。"
     scopeNote := "不推导无限期扣押或自动续押。"
     externalFacts := ["三十日内已起诉或申请仲裁、申请扣押时诉讼或仲裁正在进行。"] },
   fun f => (f.timelySuit.or f.timelyArbitration).or (f.duringSuit.or f.duringArbitration)⟩

theorem limit_iff (d : Nat) : pastLimit.expected d = .established ↔ 30 < d := by
  simp [pastLimit]

theorem independent_routes (f : Proceedings) :
    unlimited.expected f = .established ↔
      (f.timelySuit = .established ∨ f.timelyArbitration = .established) ∨
      f.duringSuit = .established ∨ f.duringArbitration = .established := by
  simp only [unlimited, either]

/-- 已核实仅走仲裁途径且非仲裁中申请扣押时，申请仲裁的日序决定例外。 -/
theorem arbitration_day (d : Nat) :
    unlimited.expected ⟨.negated, inTime.expected d, .negated, .negated⟩ =
      (if d ≤ 30 then .established else .negated) := by
  by_cases h : d ≤ 30
  · simp only [unlimited, inTime, pastLimit, ite_eq_right (Nat.not_lt.mpr h), ite_eq_left h]
    rfl
  · simp only [unlimited, inTime, pastLimit, ite_eq_left (Nat.lt_of_not_le h), ite_eq_right h]
    rfl

-- 第18条
/-- 被请求人提供担保与当事人有正当理由申请解除分别触发及时解除义务。 -/
@[legal_model] def release : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 18, "1"⟩,
       "被请求人提供担保，或者当事人有正当理由申请解除海事请求保全的，海事法院应当及时解除保全。"⟩
     methods := [.literal]
     conclusion := "申请解除须有正当理由，提供担保一支不要求另行申请。"
     scopeNote := "限被请求人的担保，不含申请人提供的担保。"
     externalFacts := ["已提供担保、当事人申请解除、申请具有正当理由。"] },
   fun security request reason => security.or (request.and reason)⟩

theorem release_iff (s a r : FactStatus) :
    release.expected s a r = .established ↔
      s = .established ∨ (a = .established ∧ r = .established) := by
  simp only [release, either, FactStatus.and_eq_established_iff]

/-- 对同一船舶保全，限起诉及依约仲裁的适用路径已查明的通常情形。
按适用路径填报限内有效启动，不能确认是否依约时不填否定。 -/
@[legal_model] def releaseOrReturn : LegalModel (Nat → Proceedings → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 18, "2"⟩,
       "海事请求人在本法规定的期间内，未提起诉讼或者未按照仲裁协议申请仲裁的，海事法院应当及时解除保全或者返还担保。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨pastLimit.reading.source, .relatedProvision, "船舶一般期限。"⟩,
                    ⟨unlimited.reading.source, .relatedProvision, "两种不受限情形。"⟩]
     conclusion := "起诉与依约申请仲裁按适用程序择一。超过三十日又无两种除外事由才触发本支。"
     scopeNote := "只核及时解除或返还的通常触发条件，不选择处分。另有和解或担保期限协议的效力另核。"
     externalFacts := ["法定日序、限内有效启动本案、程序中申请扣押。"] },
   fun d f => (pastLimit.expected d).and (unlimited.expected f).not⟩

theorem lapse_iff (d : Nat) (f : Proceedings) :
    releaseOrReturn.expected d f = .established ↔ 30 < d ∧
      (f.timelySuit = .negated ∧ f.timelyArbitration = .negated) ∧
      f.duringSuit = .negated ∧ f.duringArbitration = .negated := by
  simp only [releaseOrReturn, FactStatus.and_eq_established_iff, limit_iff,
    negative, unlimited, FactStatus.or_eq_negated_iff]

theorem last_day (f : Proceedings) :
    releaseOrReturn.expected 29 f = .negated ∧
    releaseOrReturn.expected 30 f = .negated ∧
    releaseOrReturn.expected 31 f = (unlimited.expected f).not := by
  exact ⟨rfl, rfl, FactStatus.established_and _⟩

theorem late_unknown (d : Nat) (hd : 30 < d) :
    releaseOrReturn.expected d ⟨.negated, .undetermined, .negated, .negated⟩ = .undetermined ∧
    releaseOrReturn.expected d ⟨.negated, .negated, .undetermined, .negated⟩ = .undetermined := by
  unfold releaseOrReturn
  simp only [(limit_iff d).mpr hd]
  exact ⟨rfl, rfl⟩

-- 第29条
/-- 海事请求人向扣船海事法院提出拍卖申请时的事实。届满需另证，不以日序替代。 -/
@[legal_model] structure SaleFacts where
  periodExpired : FactStatus
  respondentSecured : FactStatus
  unsuitableToContinue : FactStatus
  suitAlreadyFiled : FactStatus
  arbitrationAlreadyRequested : FactStatus

@[legal_model] def mayApply : LegalModel (SaleFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 29, "1"⟩,
       "船舶扣押期间届满，被请求人不提供担保，而且船舶不宜继续扣押的，海事请求人可以在提起诉讼或者申请仲裁后，向扣押船舶的海事法院申请拍卖船舶。"⟩
     methods := [.literal]
     conclusion := "届满、未提供担保、不宜续押须并存，申请前还须已起诉或申请仲裁。"
     scopeNote := "仅海事请求人向扣船海事法院申请的实体条件，不决定准予拍卖。"
     externalFacts := ["具体期间届满、被请求人提供担保与否、继续扣押适宜性、本案程序先后。"] },
   fun f => f.periodExpired.and (f.respondentSecured.not.and
     (f.unsuitableToContinue.and (f.suitAlreadyFiled.or f.arbitrationAlreadyRequested)))⟩

theorem sale_iff (f : SaleFacts) :
    mayApply.expected f = .established ↔ f.periodExpired = .established ∧
      f.respondentSecured = .negated ∧ f.unsuitableToContinue = .established ∧
      (f.suitAlreadyFiled = .established ∨ f.arbitrationAlreadyRequested = .established) := by
  simp only [mayApply, FactStatus.and_eq_established_iff, negative, either]

/-- 同一被请求人担保事实对解除与拍卖申请产生不同作用。 -/
theorem secured (a r : FactStatus) (f : SaleFacts) :
    release.expected .established a r = .established ∧
    mayApply.expected { f with respondentSecured := .established } = .negated := by
  rcases f with ⟨e,s,u,l,b⟩
  cases e <;> exact ⟨rfl, rfl⟩

example : mayApply.expected ⟨.undetermined, .negated, .established,
    .established, .negated⟩ = .undetermined := by decide

-- 第30条
/-- 三个输出分别为不服裁定的当事人申请复议是否合时合次、
法院收到复议申请后的决定是否合时、当前是否因复议而停执。 -/
@[legal_model] def review :
    LegalModel (Nat → Nat → Nat → FactStatus → Bool × Bool × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "2000-07-01", 30, "2"⟩,
       "当事人对裁定不服的，可以在收到裁定书之日起五日内申请复议一次。海事法院应当在收到复议申请之日起五日内作出复议决定。复议期间停止裁定的执行。"⟩
     methods := [.literal]
     conclusion := "两段五日分从收到裁定书、收到申请起算。一次限制只针对申请，复议期间停执。"
     scopeNote := "各项独立核查，申请合时合次不推定已经进入复议。"
     externalFacts := ["申请日序、此前申请次数、决定日序、是否处于复议期间。日序零为收件当日。"] },
   fun filed prior decided pending =>
     (decide (filed ≤ 5 ∧ prior = 0), decide (decided ≤ 5), pending)⟩

theorem review_limits (a n d : Nat) (p : FactStatus) :
    ((review.expected a n d p).1 = true ↔ a ≤ 5 ∧ n = 0) ∧
    ((review.expected a n d p).2.1 = true ↔ d ≤ 5) ∧
    (review.expected a n d p).2.2 = p := by
  simp [review]

theorem separate_deadlines (p : FactStatus) (n : Nat) :
    review.expected 4 0 6 p = (true, false, p) ∧
    review.expected 5 0 5 p = (true, true, p) ∧
    review.expected 6 0 4 p = (false, true, p) ∧
    review.expected 5 (n + 1) 5 p = (false, true, p) := by
  simp [review]

-- 法源定位回归。即便计算不变，错引相邻条或把项挂在其他款下也应失败。
example : original.reading.supporting.map (fun e => e.source.provision.article) = [23] := by decide

example :
    [original.reading.source, other.reading.source, eligible.reading.source,
     barred.reading.source, insufficiency.reading.source, performance.reading.source,
     discharge.reading.source, pastLimit.reading.source, inTime.reading.source, unlimited.reading.source,
     release.reading.source, releaseOrReturn.reading.source, mayApply.reading.source,
     review.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(23, "1.2"), (23, "2"), (23, "3"), (24, "1"), (24, "1.1"), (24, "1.2"),
     (24, "1.3"), (28, "1"), (28, "2"), (28, "2"), (18, "1"), (18, "2"), (29, "1"), (30, "2")] := by
  decide

end CnLaw.Semantics.Maritime.ShipArrest

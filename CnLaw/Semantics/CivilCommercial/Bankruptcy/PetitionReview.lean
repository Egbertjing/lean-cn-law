import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国企业破产法》申请、受理审查与程序转换
2006-08-27 公布，2007-06-01 施行。https://xzfy.moj.gov.cn/c/2021-01-06/487747.shtml

第2、7条区分直接申请重整的两种主体。第10至12条分别核对各段期间和说明理由。
第70、95条比较受理后的申请条件。限同一企业法人、同一案件，按已核实身份分别调用。
日数从各自法定事件起依法计入，起算、补正扣除、期末顺延及事件先后由外部核定。
none 表示无法核定，不用零日代替。结果只及所查要件，不替法院裁判。
-/

namespace CnLaw.Semantics.Bankruptcy.PetitionReview
open CnLaw CnLaw.Organization

/-- 同一企业法人的清偿事实。风险指明显丧失清偿能力的可能。 -/
@[legal_model] structure Finances where
  unpaidDue : FactStatus
  insufficientAssets : FactStatus
  manifestInability : FactStatus
  risk : FactStatus

@[legal_model] def cause : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 2, "1"⟩,
       "企业法人不能清偿到期债务，并且资产不足以清偿全部债务或者明显缺乏清偿能力的，依照本法规定清理债务。"⟩
     methods := [.literal]
     conclusion := "不能清偿到期债务为共同条件，资产不足与明显缺乏清偿能力择一。"
     scopeNote := "判断企业法人清理债务的原因，不推定欠款事实或资产价值。" },
   fun due assets inability => due.and (assets.or inability)⟩

@[legal_model] def rescue : LegalModel (Finances → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 2, "2"⟩,
       "企业法人有前款规定情形，或者有明显丧失清偿能力可能的，可以依照本法规定进行重整。"⟩
     methods := [.systematic]
     supporting := [⟨cause.reading.source, .relatedProvision, "前款的完整破产原因。"⟩]
     conclusion := "明显丧失清偿能力的可能独立满足重整原因。"
     scopeNote := "风险单独成立的效果限于本款的重整判断。" },
   fun f => (cause.expected f.unpaidDue f.insufficientAssets f.manifestInability).or f.risk⟩

theorem cause_iff (d a m : FactStatus) :
    cause.expected d a m = .established ↔
      d = .established ∧ (a = .established ∨ m = .established) := by
  cases d <;> cases a <;> cases m <;> decide

theorem rescue_absent (f : Finances) :
    rescue.expected f = .negated ↔
      (f.unpaidDue = .negated ∨
       (f.insufficientAssets = .negated ∧ f.manifestInability = .negated)) ∧
      f.risk = .negated := by
  rw [show rescue.expected f = (cause.expected f.unpaidDue f.insufficientAssets
    f.manifestInability).or f.risk from rfl, FactStatus.or_eq_negated_iff]
  rcases f with ⟨d,a,m,r⟩
  cases d <;> cases a <;> cases m <;> cases r <;> decide

/-- 分别问两个已核实身份的申请人能否满足直接申请重整的财务条件。 -/
@[legal_model] def debtor : LegalModel (Finances → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 7, "1"⟩,
       "债务人有本法第二条规定的情形，可以向人民法院提出重整、和解或者破产清算申请。"⟩
     methods := [.systematic]
     supporting := [⟨rescue.reading.source, .relatedProvision, "重整原因。"⟩,
       ⟨⟨⟨.registered "cn_03_020", "2007-06-01", 70, "1"⟩,
       "债务人或者债权人可以依照本法规定，直接向人民法院申请对债务人进行重整。"⟩, .relatedProvision, "直接申请重整。"⟩]
     conclusion := "债务人申请重整适用第二条第二款。"
     scopeNote := "不推论仅有风险时能否申请和解、清算。" },
   rescue.expected⟩

@[legal_model] def creditor : LegalModel (Finances → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 7, "2"⟩,
       "债务人不能清偿到期债务，债权人可以向人民法院提出对债务人进行重整或者破产清算的申请。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_03_020", "2007-06-01", 70, "1"⟩,
       "债务人或者债权人可以依照本法规定，直接向人民法院申请对债务人进行重整。"⟩, .relatedProvision, "债权人直接申请重整。"⟩]
     conclusion := "债权人申请重整查不能清偿到期债务，无须在本款另证资不抵债。"
     scopeNote := "只核申请原因，不判证据充分、异议成立或应予受理。" },
   Finances.unpaidDue⟩

theorem risk_only (a m : FactStatus) :
    let f : Finances := ⟨.negated, a, m, .established⟩
    debtor.expected f = .established ∧ creditor.expected f = .negated := by
  cases a <;> cases m <;> decide

theorem unpaid_only (a m r : FactStatus) :
    let f : Finances := ⟨.established, a, m, r⟩
    creditor.expected f = .established ∧
    (debtor.expected f = .negated ↔ a = .negated ∧ m = .negated ∧ r = .negated) := by
  cases a <;> cases m <;> cases r <;> decide

example : debtor.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined := rfl

/-- 核定日数与含本数上限的通用比较。 -/
@[legal_auxiliary "通用可选自然数上界比较，不指定起算事件或法定长度"]
def within (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if n ≤ limit then .established else .negated

/-- 依次输入收申请至通知、债务人收通知至提出异议的计入日数。各自判断。 -/
@[legal_model] def noticeAndObjection :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 10, "1"⟩,
       "债权人提出破产申请的，人民法院应当自收到申请之日起五日内通知债务人。债务人对申请有异议的，应当自收到人民法院的通知之日起七日内向人民法院提出。人民法院应当自异议期满之日起十日内裁定是否受理。"⟩
     methods := [.literal]
     conclusion := "通知与异议各有起点。五日、七日均含末日。"
     scopeNote := "限债权人申请且债务人有异议。通知日与收通知日不预设相同。" },
   fun notice objection => (within 5 notice, within 7 objection)⟩

theorem notice_limits (n o : Nat) :
    (noticeAndObjection.expected (some n) (some o) =
      (if n < 6 then .established else .negated, if o < 8 then .established else .negated)) := by
  simp only [noticeAndObjection, within]
  simp [Nat.lt_succ_iff]

/-- 只判延长许可。是否实际行使须另核。 -/
@[legal_model] def extension : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 10, "3"⟩,
       "有特殊情况需要延长前两款规定的裁定受理期限的，经上一级人民法院批准，可以延长十五日。"⟩
     methods := [.literal]
     conclusion := "特殊情况确需延长且经上一级人民法院批准，才有延长许可。"
     scopeNote := "只及受理裁定，不延长通知、异议或送达期限。" },
   fun need approval => need.and approval⟩

theorem permission_iff (n a : FactStatus) :
    extension.expected n a = .established ↔ n = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff n a

/-- 已核实未延长时按原期。有延长记录而许可未证实，不能认定记录有效。
行使与否未明时，仅在两种期限结论相同或许可已排除时给出确定结果。 -/
@[legal_model] def ruling (base : Nat) (days : Option Nat)
    (need approval used : FactStatus) : FactStatus :=
  let permit := extension.expected need approval
  let ordinary := within base days
  let longer := within (base + 15) days
  match used with
  | .negated => ordinary
  | .established => if permit = .established then longer else .undetermined
  | .undetermined => if permit = .negated ∨ ordinary = longer then ordinary else .undetermined

@[legal_model] def afterObjection :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 10, "1"⟩,
       "债权人提出破产申请的，人民法院应当自收到申请之日起五日内通知债务人。债务人对申请有异议的，应当自收到人民法院的通知之日起七日内向人民法院提出。人民法院应当自异议期满之日起十日内裁定是否受理。"⟩
     methods := [.systematic]
     supporting := [⟨extension.reading.source, .relatedProvision, "延长十五日。"⟩]
     conclusion := "债权人申请以异议期满为起点，原期十日。"
     scopeNote := "仅核裁定期限上限。异议期满尚未核定时不从收件日推算。" },
   ruling 10⟩

@[legal_model] def afterReceipt :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 10, "2"⟩,
       "除前款规定的情形外，人民法院应当自收到破产申请之日起十五日内裁定是否受理。"⟩
     methods := [.systematic]
     supporting := [⟨extension.reading.source, .relatedProvision, "延长十五日。"⟩]
     conclusion := "其他申请从收到破产申请起算十五日。"
     scopeNote := "仅核裁定期限上限，不含债权人申请。" },
   ruling 15⟩

theorem ordinary_limits (d : Nat) (n a : FactStatus) :
    afterObjection.expected (some d) n a .negated =
      (if d < 11 then .established else .negated) ∧
    afterReceipt.expected (some d) n a .negated =
      (if d < 16 then .established else .negated) := by
  simp only [afterObjection, afterReceipt, ruling, within]
  simp [Nat.lt_succ_iff]

theorem extended_limits (d : Nat) :
    afterObjection.expected (some d) .established .established .established =
      (if d < 26 then .established else .negated) ∧
    afterReceipt.expected (some d) .established .established .established =
      (if d < 31 then .established else .negated) := by
  simp only [afterObjection, afterReceipt, ruling, within, extension]
  simp [Nat.lt_succ_iff, FactStatus.established_and]

theorem extension_uncertain (d : Nat) :
    afterObjection.expected (some d) .established .established .undetermined = .undetermined ↔
      10 < d ∧ d ≤ 25 := by
  simp [afterObjection, ruling, within, extension, FactStatus.established_and]
  by_cases h : d ≤ 10 <;> by_cases k : d ≤ 25 <;> simp [h,k] <;> omega

theorem unsupported_extension (d : Option Nat) (n a : FactStatus)
    (h : n ≠ .established ∨ a ≠ .established) :
    afterObjection.expected d n a .established = .undetermined ∧
    afterReceipt.expected d n a .established = .undetermined := by
  have hp : extension.expected n a ≠ .established := by
    intro he
    obtain ⟨hn, ha⟩ := (permission_iff n a).mp he
    simp [hn, ha] at h
  simp [afterObjection, afterReceipt, ruling, hp]

theorem missing_clocks (n a u : FactStatus) (x : Option Nat) :
    (noticeAndObjection.expected none x).1 = .undetermined ∧
    (noticeAndObjection.expected x none).2 = .undetermined ∧
    afterObjection.expected none n a u = .undetermined ∧
    afterReceipt.expected none n a u = .undetermined := by
  cases u <;> simp [noticeAndObjection, afterObjection, afterReceipt, ruling, within]

/-- 自作出受理裁定至送达申请人，按核定计入日数查上限。 -/
@[legal_model] def acceptanceService : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 11, "1"⟩,
       "人民法院受理破产申请的，应当自裁定作出之日起五日内送达申请人。"⟩
     methods := [.literal]
     conclusion := "受理后向申请人送达的五日从裁定作出起算，末日计入。"
     scopeNote := "不判断向债务人另行送达及债务人提交材料。" },
   within 5⟩

/-- 不受理时分别查送达期限与说明理由，输出两项要求是否共同满足。 -/
@[legal_model] def refusal : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 12, "1"⟩,
       "人民法院裁定不受理破产申请的，应当自裁定作出之日起五日内送达申请人并说明理由。申请人对裁定不服的，可以自裁定送达之日起十日内向上一级人民法院提起上诉。"⟩
     methods := [.literal]
     conclusion := "不受理也须自作出裁定起五日内送达申请人，另须说明理由。"
     scopeNote := "只查首句，不判断上诉与受理后的驳回。" },
   fun d reasons => (within 5 d).and reasons⟩

theorem service_limits (d : Nat) (r : FactStatus) :
    acceptanceService.expected (some d) = (if d < 6 then .established else .negated) ∧
    refusal.expected (some d) r = (if d < 6 then r else .negated) := by
  by_cases h : d ≤ 5 <;> cases r <;>
    simp [acceptanceService, refusal, within, Nat.lt_succ_iff, h] <;> rfl

theorem missing_service (r : FactStatus) :
    acceptanceService.expected none = .undetermined ∧
    refusal.expected none r = (if r = .negated then .negated else .undetermined) := by
  cases r <;> decide

/-- 本次请求时已经受理、已经宣告破产分别取证。宣告与明确未受理相冲突。 -/
@[legal_model] def interval : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 70, "2"⟩,
       "债权人申请对债务人进行破产清算的，在人民法院受理破产申请后、宣告债务人破产前，债务人或者出资额占债务人注册资本十分之一以上的出资人，可以向人民法院申请重整。"⟩
     methods := [.literal]
     conclusion := "受理之后且破产宣告之前才在期间内。"
     scopeNote := "只查先后。同日先后不明保留未定，宣告却未受理的记录须复查。" },
   fun accepted declared =>
     if accepted = .negated ∧ declared = .established then .undetermined
     else accepted.and declared.not⟩

/-- 输入核定的出资额和注册资本（分）。注册资本为零或出资超过分母时待复核。 -/
@[legal_model] def stake : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := interval.reading.source
     methods := [.literal]
     conclusion := "十分之一以上含本数，直接交叉相乘，不舍入。"
     scopeNote := "仅核出资比例，未查明金额或无法按同一口径比较时未定。"
     externalFacts := ["申请人出资人身份、可比的出资额和债务人注册资本。"] },
   fun record => match record with
   | none => .undetermined
   | some (x,c) => if c = 0 ∨ c < x then .undetermined
                   else FactStatus.ofBool (VotingThreshold.atLeastTenth.meets x c)⟩

/-- 债权人申请清算后，分别返回债务人和出资人所需的转换条件。
首个参数表示原申请是否为债权人提出的破产清算申请。 -/
@[legal_model] def conversion :
    LegalModel (FactStatus → FactStatus → FactStatus → Option (Nat × Nat) →
      FactStatus × FactStatus) :=
  ⟨{ source := interval.reading.source
     methods := [.literal]
     conclusion := "两类申请人共用原申请类型与期间，出资比例仅约束出资人。"
     scopeNote := "仅查本款的转换条件，不判断法院应否裁定重整。" },
   fun original a d amounts =>
     let period := interval.expected a d
     let common := original.and period
     if a = .negated ∧ d = .established then (.undetermined, .undetermined)
     else (common, common.and (stake.expected amounts))⟩

theorem stake_unknown (p : Option (Nat × Nat)) :
    stake.expected p = .undetermined ↔
      (match p with
       | none => True
       | some (x,c) => c = 0 ∨ x > c) := by
  rcases p with _ | ⟨x,c⟩
  · simp [stake]
  by_cases h : c = 0 ∨ c < x
  · simp [stake,h]
  · simp [stake,h]
    cases VotingThreshold.atLeastTenth.meets x c <;> decide

theorem stake_iff (x c : Nat) :
    stake.expected (some (x,c)) = .established ↔
      0 < c ∧ x ≤ c ∧ c ≤ 10 * x := by
  simp only [stake, VotingThreshold.atLeastTenth, VotingThreshold.RatioThreshold.meets,
    Nat.one_mul]
  split
  · simp; omega
  · by_cases h : c ≤ 10 * x <;> simp [h, FactStatus.ofBool] <;> omega

theorem conversion_iff (o a d : FactStatus) (p : Option (Nat × Nat)) :
    (conversion.expected o a d p).2 = .established ↔
      o = .established ∧ a = .established ∧ d = .negated ∧
      stake.expected p = .established := by
  cases a <;> cases d <;>
    simp [conversion, interval, FactStatus.and_eq_established_iff, FactStatus.not]

theorem one_fen (k : Nat) (hk : 0 < k) :
    let check := fun x => conversion.expected .established .established .negated
        (some (x, 10 * k))
    check (k - 1) = (.established, .negated) ∧
    check k = (.established, .established) ∧
    check (k + 1) = (.established, .established) := by
  have lo : 10 * (k - 1) < 10 * k := by omega
  have hi : 10 * k ≤ 10 * (k + 1) := by omega
  simp [conversion, interval, stake, VotingThreshold.atLeastTenth,
    VotingThreshold.RatioThreshold.meets, FactStatus.established_and, FactStatus.not,
    show 10 * k ≠ 0 by omega, show ¬10 * k < k - 1 by omega,
    show ¬10 * k < k by omega, show ¬10 * k < k + 1 by omega, Nat.not_le.mpr lo, hi]
  decide

/-- 债务人受理后申请和解，合查期间与提出草案两项要求。 -/
@[legal_model] def settlement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 95, "1"⟩,
       "债务人可以依照本法规定，直接向人民法院申请和解；也可以在人民法院受理破产申请后、宣告债务人破产前，向人民法院申请和解。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_03_020", "2007-06-01", 95, "2"⟩,
       "债务人申请和解，应当提出和解协议草案。"⟩, .relatedProvision, "申请时提出草案的义务。"⟩,
       ⟨interval.reading.source, .relatedProvision, "仅复用相同的期间表述。"⟩]
     conclusion := "在受理后、宣告前提出且附和解协议草案。此处未限定原申请为债权人申请清算。"
     scopeNote := "限债务人受理后申请，不判断直接申请、法院裁定或协议认可。" },
   fun a d draft =>
     if a = .negated ∧ d = .established then .undetermined
     else (interval.expected a d).and draft⟩

theorem settlement_iff (a d draft : FactStatus) :
    settlement.expected a d draft = .established ↔
      a = .established ∧ d = .negated ∧ draft = .established := by
  cases a <;> cases d <;> cases draft <;> decide

theorem different_origins (p : Option (Nat × Nat)) :
    conversion.expected .negated .established .negated p = (.negated, .negated) ∧
    settlement.expected .established .negated .established = .established := by
  exact ⟨rfl,rfl⟩

theorem inconsistent_record (o draft : FactStatus) (p : Option (Nat × Nat)) :
    conversion.expected o .negated .established p = (.undetermined, .undetermined) ∧
    settlement.expected .negated .established draft = .undetermined := by
  exact ⟨rfl,rfl⟩


-- 破产宣告之后与尚未受理均在期间之外，不能同矛盾记录混淆。
example : interval.expected .established .established = .negated ∧
    interval.expected .negated .negated = .negated ∧
    conversion.expected .established .established .established (some (1,10)) =
      (.negated, .negated) ∧
    settlement.expected .negated .negated .established = .negated := by decide

-- 只缺出资证据，不影响债务人。是否行使延长权不明且明确未批准时仍用原期。
example : conversion.expected .established .established .negated none =
    (.established, .undetermined) := rfl

example : afterReceipt.expected (some 16) .established .negated .undetermined = .negated := rfl

-- 按模型定义顺序核对主法源，并按模型分别核对配套条文。
example :
    let sources := [cause.reading.source, rescue.reading.source, debtor.reading.source,
      creditor.reading.source, noticeAndObjection.reading.source, extension.reading.source,
      afterObjection.reading.source, afterReceipt.reading.source, acceptanceService.reading.source,
      refusal.reading.source, interval.reading.source, stake.reading.source,
      conversion.reading.source, settlement.reading.source]
    let supporting := [rescue.reading.supporting, debtor.reading.supporting,
      creditor.reading.supporting, afterObjection.reading.supporting,
      afterReceipt.reading.supporting, settlement.reading.supporting]
    sources.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(2,"1"), (2,"2"), (7,"1"), (7,"2"), (10,"1"), (10,"3"), (10,"1"), (10,"2"),
       (11,"1"), (12,"1"), (70,"2"), (70,"2"), (70,"2"), (95,"1")] ∧
    supporting.map (fun refs => refs.map (fun s =>
      (s.source.provision.article, s.source.provision.paragraph))) =
      [[(2,"1")], [(2,"2"), (70,"1")], [(70,"1")], [(10,"3")], [(10,"3")],
       [(95,"2"), (70,"2")]] := by decide

end CnLaw.Semantics.Bankruptcy.PetitionReview

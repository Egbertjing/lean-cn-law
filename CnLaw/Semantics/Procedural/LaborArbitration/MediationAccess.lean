import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国劳动争议调解仲裁法》调解、仲裁入口与证据
2007-12-29通过，2008-05-01施行。第5、14至16条查申请依据，第29条查受理阶段，
第6、39条对照用人单位举证义务和仲裁庭指定期限。每次限同一劳动争议、同一事项。
https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml
办案规则（2017-07-01施行）https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356204.shtml
只判各引句的条件。期间输入已核定的计入日数，起算、顺延和截止时点在外部处理。
-/

namespace CnLaw.Semantics.LaborArbitration.MediationAccess
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的逻辑展开"]
private theorem either_pos (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 已收到申请。输入截至观察时已经完整经过的计期日数，及期内截至观察时未达成协议的事实。 -/
@[legal_model] def elapsedGround : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 14, "3"⟩,
       "自劳动争议调解组织收到调解申请之日起十五日内未达成调解协议的，当事人可以依法申请仲裁。"⟩
     methods := [.literal]
     conclusion := "第十五日届满才满足时间条件。查截至期满是否未达成协议。"
     scopeNote := "只查届满事由，不处理事后另达成协议的效力。"
     externalFacts := ["调解组织收件后已届满的计期日数、期内截至观察时未达成协议。"] },
   fun days noDeal => (match days with
     | none => FactStatus.undetermined
     | some n => FactStatus.ofBool (decide (15 ≤ n))).and noDeal⟩

theorem elapsed_iff (d : Option Nat) (a : FactStatus) :
    elapsedGround.expected d a = .established ↔
      (∃ n, d = some n ∧ 15 ≤ n) ∧ a = .established := by
  cases d with
  | none => simp [elapsedGround, FactStatus.and_eq_established_iff]
  | some n => by_cases h : 15 ≤ n <;> simp [elapsedGround, FactStatus.and_eq_established_iff,
      h, FactStatus.ofBool]

theorem fifteen_days (a : FactStatus) :
    elapsedGround.expected (some 14) a = .negated ∧
    elapsedGround.expected (some 15) a = a ∧ elapsedGround.expected (some 16) a = a ∧
    elapsedGround.expected none a = FactStatus.undetermined.and a := by
  cases a <;> decide

/-- 第5条前两种仲裁事由可独立成立，第三种另查第15条。 -/
@[legal_model] def directGround : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 5, "1"⟩,
       "不愿调解、调解不成或者达成调解协议后不履行的，可以向劳动争议仲裁委员会申请仲裁"⟩
     methods := [.literal]
     conclusion := "不愿调解和调解不成各自足以支持当事人申请仲裁。"
     scopeNote := "仅查前两项，不据此认定已受理。"
     externalFacts := ["当事人不愿调解、调解已经失败分别核定。"] },
   fun unwilling failed => unwilling.or failed⟩

theorem direct_iff (u f : FactStatus) :
    directGround.expected u f = .established ↔ u = .established ∨ f = .established :=
  either_pos u f

/-- 在已经申请调解但提前失败的情形，不能把十五日当成统一等待期。 -/
theorem early_failure (d : Nat) (h : d < 15) (u : FactStatus) :
    directGround.expected u .established = .established ∧
    elapsedGround.expected (some d) .established = .negated := by
  refine ⟨(direct_iff _ _).mpr (.inr rfl), ?_⟩
  simp [elapsedGround, Nat.not_le.mpr h, FactStatus.ofBool]
  <;> rfl

/-- 每方分别核定签名和盖章，不要求双方采用同一方式。 -/
@[legal_model] structure Endorsement where
  signed : FactStatus
  sealed : FactStatus

@[legal_model] def effectiveForm :
    LegalModel (Endorsement → Endorsement → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 14, "2"⟩,
       "调解协议书由双方当事人签名或者盖章，经调解员签名并加盖调解组织印章后生效，对双方当事人具有约束力，当事人应当履行。"⟩
     methods := [.literal]
     conclusion := "每方可签名或盖章，调解员签名与调解组织印章则须兼具。"
     scopeNote := "已达成并制作的协议书，仅检查生效形式，不推断内容合法性。"
     externalFacts := ["双方各自签章、调解员签名、调解组织印章。"] },
   fun w e mediator stamp => ((w.signed.or w.sealed).and (e.signed.or e.sealed)).and
     (mediator.and stamp)⟩

theorem form_iff (w e : Endorsement) (m s : FactStatus) :
    effectiveForm.expected w e m s = .established ↔
      ((w.signed = .established ∨ w.sealed = .established) ∧
       (e.signed = .established ∨ e.sealed = .established)) ∧
      m = .established ∧ s = .established := by
  simp only [effectiveForm, FactStatus.and_eq_established_iff, either_pos]

theorem mixed_signatures (s : FactStatus) :
    effectiveForm.expected ⟨.established, .negated⟩ ⟨.negated, .established⟩ .established s = s := by
  cases s <;> rfl

/-- 对申请人的相对方所负的一项协议义务，检查约定期限届满和期内未履行。 -/
@[legal_model] def defaultGround : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 15, "1"⟩,
       "达成调解协议后，一方当事人在协议约定期限内不履行调解协议的，另一方当事人可以依法申请仲裁。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨effectiveForm.reading.source, .relatedProvision, "履行义务以协议约束力为基础。"⟩]
     conclusion := "另一方申请仲裁须查约定期限已届及义务方期内未履行。"
     scopeNote := "协议约束力不足以确认时留待复核，不据形式欠缺排除其他请求。"
     externalFacts := ["已达成协议对该义务的约束力、约定期限是否已届、相对方期内未履行。"] },
   fun binding due unpaid =>
     if binding = .established then due.and unpaid else .undetermined⟩

theorem default_iff (b d u : FactStatus) :
    defaultGround.expected b d u = .established ↔
      b = .established ∧ d = .established ∧ u = .established := by
  cases b <;> simp [defaultGround, FactStatus.and_eq_established_iff]

theorem binding_pending (b d u : FactStatus) (h : b ≠ .established) :
    defaultGround.expected b d u = .undetermined := by simp [defaultGround, h]

/-- 第16条列举的支付事项，限协议所涉给付。 -/
@[legal_model, legal_non_action] inductive Payment where
  | arrears -- 拖欠劳动报酬
  | medical -- 工伤医疗费
  | compensation -- 经济补偿
  | damages -- 赔偿金
  deriving DecidableEq

@[legal_model] def paymentKinds : LegalModel (List Payment) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 16, "1"⟩,
       "拖欠劳动报酬、工伤医疗费、经济补偿或者赔偿金"⟩
     methods := [.literal]
     conclusion := "任一所列事项均可进入本条申请条件的审查。"
     scopeNote := "仅此条的给付类型。" },
   [.arrears, .medical, .compensation, .damages]⟩

@[legal_model] def paymentTerms : LegalModel.EnumerationMapping paymentKinds :=
  { entries := [("拖欠劳动报酬", [.arrears]), ("工伤医疗费", [.medical]),
                ("经济补偿", [.compensation]), ("赔偿金", [.damages])] }

/-- 对每种给付核定本项是否属于该种。均否表示其他事项。 -/
@[legal_model] def orderGround :
    LegalModel (FactStatus → (Payment → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 16, "1"⟩,
       "因支付拖欠劳动报酬、工伤医疗费、经济补偿或者赔偿金事项达成调解协议，用人单位在协议约定期限内不履行的，劳动者可以持调解协议书依法向人民法院申请支付令。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨defaultGround.reading.source, .relatedProvision, "相对方固定为用人单位，沿用同一履行事实。"⟩]
     conclusion := "劳动者须持协议书，事项在列且用人单位在约定期限内未履行。"
     scopeNote := "只查劳动者申请的特别根据，不判断法院发令或督促程序的其他条件。"
     externalFacts := ["申请人为劳动者且相对方为用人单位、事项分类、协议约束力、期限届满、单位期内未履行、劳动者持协议书。"] },
   fun workerAgainstEmployer kind binding due unpaid document =>
     let listed := paymentKinds.expected.foldr (fun k acc => (kind k).or acc) .negated
     if workerAgainstEmployer = .established then
       (defaultGround.expected binding due unpaid).and (listed.and document)
     else .undetermined⟩

theorem order_iff (actor : FactStatus) (k : Payment → FactStatus) (b d u p : FactStatus) :
    orderGround.expected actor k b d u p = .established ↔
      actor = .established ∧ (b = .established ∧ d = .established ∧ u = .established) ∧
      (k .arrears = .established ∨ k .medical = .established ∨
       k .compensation = .established ∨ k .damages = .established) ∧ p = .established := by
  cases actor <;> simp [orderGround, paymentKinds, FactStatus.and_eq_established_iff, default_iff, either_pos]

theorem party_pending (actor : FactStatus) (k : Payment → FactStatus) (b d u p : FactStatus)
    (h : actor ≠ .established) :
    orderGround.expected actor k b d u p = .undetermined := by simp [orderGround, h]

theorem document_matters (k : Payment → FactStatus) (h : k .arrears = .established) :
    defaultGround.expected .established .established .established = .established ∧
    ∀ p, orderGround.expected .established k .established .established .established p = p := by
  refine ⟨rfl, fun p => ?_⟩
  simp only [orderGround, paymentKinds, List.foldr_cons, h]
  cases p <;> rfl

/-- 仅查申请人起诉的两项依据。未决定与已拒收同时为真，须先核实记录。 -/
@[legal_model] def suitGround :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 29, "1"⟩,
       "劳动争议仲裁委员会收到仲裁申请之日起五日内，认为符合受理条件的，应当受理，并通知申请人；认为不符合受理条件的，应当书面通知申请人不予受理，并说明理由。对劳动争议仲裁委员会不予受理或者逾期未作出决定的，申请人可以就该劳动争议事项向人民法院提起诉讼。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "labor-arbitration-rules-2017" "劳动人事争议仲裁办案规则",
       "2017-07-01", 80, "1"⟩,
       "本规则规定的“三日”、“五日”、“十日”指工作日，“十五日”、“四十五日”指自然日。"⟩,
       .companionNorm, "按办案规则第30、31条办理时，五日按工作日计。"⟩]
     conclusion := "不予受理无需再等待。未作决定须过第五个工作日的截止时点。"
     scopeNote := "仅查同一事项的起诉事由，不判断通知合规、法院受理或管辖指引。"
     externalFacts := ["按办案规则核定收件后已完整届满的工作日数、不予受理、尚未决定。"] },
   fun days refused waiting =>
     if refused = .established ∧ waiting = .established then .undetermined
     else refused.or (waiting.and (match days with
       | none => .undetermined
       | some n => .ofBool (decide (5 ≤ n))))⟩

theorem suit_iff (d : Option Nat) (r w : FactStatus) :
    suitGround.expected d r w = .established ↔
      ¬ (r = .established ∧ w = .established) ∧
      (r = .established ∨ (w = .established ∧ ∃ n, d = some n ∧ 5 ≤ n)) := by
  by_cases h : r = .established ∧ w = .established
  · simp [suitGround, h]
  cases d with
  | none => simp [suitGround, h, either_pos, FactStatus.and_eq_established_iff]
  | some n => by_cases hn : 5 ≤ n <;>
      simp [suitGround, h, either_pos, FactStatus.and_eq_established_iff, hn, FactStatus.ofBool]

theorem waiting_boundary (w : FactStatus) :
    suitGround.expected (some 4) .negated w = .negated ∧
    suitGround.expected (some 5) .negated w = w ∧
    suitGround.expected (some 6) .negated w = w ∧
    suitGround.expected none .negated w = w.and .undetermined := by
  cases w <;> decide

theorem unknown_days (r w : FactStatus) :
    suitGround.expected none r w = .undetermined ↔
      r = .undetermined ∨ (r = .negated ∧ w ≠ .negated) ∨
        (r = .established ∧ w = .established) := by
  cases r <;> cases w <;> decide

theorem refusal_and_conflict (d : Option Nat) :
    suitGround.expected d .established .negated = .established ∧
    suitGround.expected d .established .established = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第6条后两分句。分别返回单位提供义务与不提供的不利后果。 -/
@[legal_model] def employerEvidence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 6, "1"⟩,
       "与争议事项有关的证据属于用人单位掌握管理的，用人单位应当提供；用人单位不提供的，应当承担不利后果。"⟩
     methods := [.literal]
     conclusion := "争议关联性和单位掌管共同触发提供义务，承担不利后果还须不提供。"
     scopeNote := "只查单位掌管证据的特别规则，不自动认定主张成立。"
     externalFacts := ["证据与争议事项有关、单位掌握管理、单位不提供。"] },
   fun related controlled withheld =>
     let duty := related.and controlled
     (duty, duty.and withheld)⟩

theorem evidence_iff (r c w : FactStatus) :
    ((employerEvidence.expected r c w).1 = .established ↔
      r = .established ∧ c = .established) ∧
    ((employerEvidence.expected r c w).2 = .established ↔
      (r = .established ∧ c = .established) ∧ w = .established) := by
  simp only [employerEvidence, FactStatus.and_eq_established_iff, and_self, iff_self]

/-- 分别核对仲裁庭可以要求限期提供的条件，及实际要求后单位承担不利后果的条件。 -/
@[legal_model] def tribunalEvidence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 39, "2"⟩,
       "劳动者无法提供由用人单位掌握管理的与仲裁请求有关的证据，仲裁庭可以要求用人单位在指定期限内提供。用人单位在指定期限内不提供的，应当承担不利后果。"⟩
     methods := [.literal]
     conclusion := "仲裁庭有权要求不等于已经指定期限。后句另查实际要求和期内未提供。"
     scopeNote := "只查本款规定的程序。实际要求与权限条件冲突时，后果待核。"
     externalFacts := ["与仲裁请求有关、单位掌管、劳动者无法提供、已要求限期提供、届满仍未提供。"] },
   fun related controlled unable ordered missed =>
     let power := (related.and controlled).and unable
     (power, if ordered = .negated then (if missed = .established then .undetermined else .negated)
       else if power = .established then ordered.and missed else .undetermined)⟩

theorem tribunal_iff (r c a o m : FactStatus) :
    ((tribunalEvidence.expected r c a o m).1 = .established ↔
      (r = .established ∧ c = .established) ∧ a = .established) ∧
    ((tribunalEvidence.expected r c a o m).2 = .established ↔
      ((r = .established ∧ c = .established) ∧ a = .established) ∧
        o = .established ∧ m = .established) := by
  constructor
  · simp only [tribunalEvidence, FactStatus.and_eq_established_iff]
  · simp only [tribunalEvidence, FactStatus.and_eq_established_iff]
    by_cases h : (r = .established ∧ c = .established) ∧ a = .established <;>
      cases o <;> cases m <;> simp [h, FactStatus.and_eq_established_iff]

theorem no_order (a : FactStatus) :
    (employerEvidence.expected .established .established .established).2 = .established ∧
    tribunalEvidence.expected .established .established a .negated .undetermined =
      (a, .negated) := by
  cases a <;> decide

theorem unsupported_order (m : FactStatus) :
    tribunalEvidence.expected .established .established .negated .established m =
      (.negated, .undetermined) := by rfl

example : orderGround.expected .established (fun _ => .negated) .established .established
    .established .established = .negated := by decide

example : elapsedGround.expected (some 0) .established = .negated ∧
    suitGround.expected (some 0) .established .negated = .established := by decide

-- 按核过的条款顺序复查定位，防止期限与条号中的相近数字一并改动。
example :
    [directGround.reading.source, employerEvidence.reading.source, effectiveForm.reading.source,
     elapsedGround.reading.source, defaultGround.reading.source, paymentKinds.reading.source,
     orderGround.reading.source, suitGround.reading.source, tribunalEvidence.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
      [(5,"1"), (6,"1"), (14,"2"), (14,"3"), (15,"1"), (16,"1"), (16,"1"), (29,"1"), (39,"2")] ∧
    suitGround.reading.supporting.map (fun s => s.source.provision.article) = [80] := by decide

end CnLaw.Semantics.LaborArbitration.MediationAccess

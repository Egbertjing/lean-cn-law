import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国刑事诉讼法》第二审程序（2018-10-26 修正施行）
第227、228、230、233、234、237、238、243条。
https://wb.flk.npc.gov.cn/flfg/PDF/da00605597e54c3099cf628755a26e67.pdf

先查启动资格与计期，再查审查范围、开庭、加刑限制、发回与审限。
每次核验同一案件，三值只回答指定条件是否成立。期限为未作扣除或顺延的日历基准。
-/

namespace CnLaw.Semantics.CriminalProcedure.AppealProcedure
open CnLaw.Semantics.OrganizationAuthority (supremeCourtOrgId)
open CnLaw CnLaw.Organization CnLaw.TimePeriod FactStatus

@[legal_model, legal_non_action] inductive Appellant where
  | defendant | privateParty | representative
  deriving DecidableEq, Repr

@[legal_model] def principals : LegalModel (List Appellant) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 227 "1"
        "被告人、自诉人和他们的法定代理人"
     methods := [.literal]
     conclusion := "法定代理人包括前两类人的法定代理人。"
     scopeNote := "仅列本处明示范围，不推定个案事实。" },
   [.defendant, .privateParty, .representative]⟩

@[legal_model] def principalsTerms : LegalModel.EnumerationMapping principals where
  entries := [("被告人", [.defendant]),
    ("自诉人", [.privateParty]),
    ("他们的法定代理人", [.representative])]

@[legal_model, legal_non_action] inductive Form where
  | written | oral
  deriving DecidableEq, Repr

@[legal_model] def forms : LegalModel (List Form) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 227 "1"
        "书状或者口头"
     methods := [.literal]
     conclusion := "两种形式任选其一。"
     scopeNote := "仅列本处明示范围，不推定个案事实。" },
   [.written, .oral]⟩

@[legal_model] def formsTerms : LegalModel.EnumerationMapping forms where
  entries := [("书状", [.written]),
    ("口头", [.oral])]

@[legal_model, legal_non_action] inductive Delegate where
  | counsel | relative
  deriving DecidableEq, Repr

@[legal_model] def delegates : LegalModel (List Delegate) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 227 "1"
        "被告人的辩护人和近亲属"
     methods := [.literal]
     conclusion := "两类人均须查被告人同意。"
     scopeNote := "仅列本处明示范围，不推定个案事实。" },
   [.counsel, .relative]⟩

@[legal_model] def delegatesTerms : LegalModel.EnumerationMapping delegates where
  entries := [("辩护人", [.counsel]),
    ("近亲属", [.relative])]

/-- 左侧为独立上诉人，右侧为须经同意者。两种形式均可，不明时不能确认手续。 -/
@[legal_model] def appeal : LegalModel (Option (Appellant ⊕ Delegate) → Option Form → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 227 "1"
        "被告人、自诉人和他们的法定代理人，不服地方各级人民法院第一审的判决、裁定，有权用书状或者口头向上一级人民法院上诉。被告人的辩护人和近亲属，经被告人同意，可以提出上诉。"
     methods := [.literal]
     conclusion := "直接上诉不另查同意，代为上诉另查同意。形式未核定时保留未定。"
     scopeNote := "核验向上一级法院提出的刑事上诉。主体不明或不在范围内传空值。"
     externalFacts := ["身份、形式、是否不服地方各级法院第一审判决或裁定、被告人是否同意。"] },
   fun who form challenged consent =>
     match who, form with
     | some (.inl _), some _ => challenged
     | some (.inr _), some _ => challenged.and consent
     | _, _ => .undetermined⟩

@[legal_model] def civilPart : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 227 "2"
        "附带民事诉讼的当事人和他们的法定代理人，可以对地方各级人民法院第一审的判决、裁定中的附带民事诉讼部分，提出上诉。"
     methods := [.literal]
     conclusion := "以附带民事诉讼当事人或其法定代理人身份，只能据此就附带民事部分上诉。"
     scopeNote := "身份不符时不评价其他上诉资格。"
     externalFacts := ["该身份、地方各级法院一审判决或裁定、所指部分是否为附带民事部分。"] },
   fun party localFirst civil =>
     if party = .established then localFirst.and civil else .undetermined⟩

theorem appeal_civil_scope (p l c : FactStatus) :
    (civilPart.expected p l c = .established ↔
      p = .established ∧ l = .established ∧ c = .established) ∧
    (p ≠ .established → civilPart.expected p l c = .undetermined) := by
  cases p <;> cases l <;> cases c <;> decide

@[legal_model] def deprivation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 227 "3"
        "对被告人的上诉权，不得以任何借口加以剥夺。"
     methods := [.literal]
     conclusion := "对已有的上诉权，剥夺即违反禁止，理由不构成抗辩。"
     scopeNote := "仅查被告人，不把所有程序审查等同于剥夺。"
     externalFacts := ["权利存在、实际剥夺。"] },
   fun hasRight deprived => hasRight.and deprived⟩

theorem appeal_deprivation_status (hasRight deprived : FactStatus) :
    (deprivation.expected hasRight deprived = .established ↔
      hasRight = .established ∧ deprived = .established) ∧
    (deprivation.expected hasRight deprived = .negated ↔
      hasRight = .negated ∨ deprived = .negated) ∧
    (deprivation.expected hasRight deprived = .undetermined ↔
      hasRight ≠ .negated ∧ deprived ≠ .negated ∧
        (hasRight = .undetermined ∨ deprived = .undetermined)) := by
  cases hasRight <;> cases deprived <;> decide

theorem appeal_principal_forms (p : Appellant) (f : Form) (c s : FactStatus) :
    appeal.expected (some (.inl p)) (some f) c s = c ∧
    deprivation.expected (appeal.expected (some (.inl .defendant)) (some f) c s) .established = c := by
  exact ⟨rfl, and_established c⟩

theorem appeal_delegated_consent (p : Delegate) (f : Form) (c s : FactStatus) :
    (appeal.expected (some (.inr p)) (some f) c s = .established ↔
      c = .established ∧ s = .established) := by
  exact and_eq_established_iff c s

theorem appeal_missing_identity (p : Option (Appellant ⊕ Delegate)) (f : Option Form)
    (c s : FactStatus) :
    appeal.expected none f c s = .undetermined ∧ appeal.expected p none c s = .undetermined := by
  cases p with
  | none => exact ⟨rfl, rfl⟩
  | some x => cases x <;> exact ⟨rfl, rfl⟩

@[legal_model] def protest : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 228 "1"
        "地方各级人民检察院认为本级人民法院第一审的判决、裁定确有错误的时候，应当向上一级人民法院提出抗诉。"
     methods := [.literal]
     conclusion := "同级一审裁判与检察院确信有错共同触发向上一级法院抗诉的义务。"
     scopeNote := "非地方各级检察院不作本条判断。"
     externalFacts := ["地方检察院资格、同级一审判决或裁定、该院认为确有错误。"] },
   fun localOffice peerFirst error =>
     if localOffice = .established then peerFirst.and error else .undetermined⟩

theorem appeal_protest_trigger (o p e : FactStatus) :
    (protest.expected o p e = .established ↔
      o = .established ∧ p = .established ∧ e = .established) ∧
    (o ≠ .established → protest.expected o p e = .undetermined) := by
  cases o <;> cases p <;> cases e <;> decide

@[legal_model, legal_non_action] inductive Decision where
  | judgment | ruling
  deriving DecidableEq, Repr

@[legal_model] def decisions : LegalModel (List Decision) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 230 "1"
        "判决书、裁定书"
     methods := [.literal]
     conclusion := "按所接文书区分期间。"
     scopeNote := "仅列本处明示范围，不推定个案事实。" },
   [.judgment, .ruling]⟩

@[legal_model] def decisionsTerms : LegalModel.EnumerationMapping decisions where
  entries := [("判决书", [.judgment]),
    ("裁定书", [.ruling])]

@[legal_model] def filing : LegalModel (Decision → Nat → Nat → Nat × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 230 "1"
        "不服判决的上诉和抗诉的期限为十日，不服裁定的上诉和抗诉的期限为五日，从接到判决书、裁定书的第二日起算。"
     methods := [.literal]
     conclusion := "用连续日序号。接到次日为第一日，末日计入。两类救济共用此区间。"
     scopeNote := "第二个输出仅表示落入计数区间，不能据此否定接到当日提出的效力。"
     externalFacts := ["接到日和核验日的日序号。"] },
   fun kind receipt day =>
     let days := match kind with
       | .judgment => 10
       | .ruling => 5
     (receipt + 1, decide (receipt < day ∧ day ≤ receipt + days))⟩

theorem appeal_next_day (k : Decision) (r : Nat) :
    (filing.expected k r r).1 = r + 1 ∧ (filing.expected k r r).2 = false ∧
    (filing.expected k r (r + 1)).2 = true := by
  cases k <;> simp [filing] <;> omega

theorem appeal_day_windows (r d : Nat) :
    ((filing.expected .judgment r d).2 = true ↔ r < d ∧ d ≤ r + 10) ∧
    ((filing.expected .ruling r d).2 = true ↔ r < d ∧ d ≤ r + 5) := by
  simp [filing]

theorem appeal_adjacent_days (r : Nat) :
    [9, 10, 11].map (fun n => (filing.expected .judgment r (r + n)).2) = [true, true, false] ∧
    [4, 5, 6].map (fun n => (filing.expected .ruling r (r + n)).2) = [true, true, false] := by
  simp [filing]

@[legal_model] def fullReview :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 233 "1"
        "第二审人民法院应当就第一审判决认定的事实和适用法律进行全面审查，不受上诉或者抗诉范围的限制。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 233 "2"
        "共同犯罪的案件只有部分被告人上诉的，应当对全案进行审查，一并处理。", .relatedProvision, "部分被告人上诉的特别要求。"⟩]
     conclusion := "分别检查事实和法律是否全面审查，以及共同犯罪部分上诉时是否全案审查并一并处理。"
     scopeNote := "限一审判决。后项表示特别义务违反，不用争议范围裁剪审查范围。"
     externalFacts := ["事实及法律审查完整性、共同犯罪仅部分被告人上诉、全案审查和一并处理。"] },
   fun facts law partialJoint whole together =>
     (facts.and law, partialJoint.and (whole.and together).not)⟩

theorem appeal_full_review_status (f l j w t : FactStatus) :
    ((fullReview.expected f l j w t).1 = .established ↔
      f = .established ∧ l = .established) ∧
    ((fullReview.expected f l j w t).1 = .negated ↔
      f = .negated ∨ l = .negated) ∧
    ((fullReview.expected f l j w t).1 = .undetermined ↔
      f ≠ .negated ∧ l ≠ .negated ∧
        (f = .undetermined ∨ l = .undetermined)) := by
  rw [show (fullReview.expected f l j w t).1 = f.and l from rfl]
  cases f <;> cases l <;> decide

-- 普通单人案件若只看事实就判全面，此例的第一分量会误报成立。
example : (fullReview.expected .established .negated .negated .established .established).1 =
    .negated := by decide

/-- 第二分量只报告特别义务的违反。未触发或两项均已完成时排除违反。 -/
theorem appeal_joint_breach_status (f l j w t : FactStatus) :
    ((fullReview.expected f l j w t).2 = .established ↔
      j = .established ∧ (w = .negated ∨ t = .negated)) ∧
    ((fullReview.expected f l j w t).2 = .negated ↔
      j = .negated ∨ (w = .established ∧ t = .established)) ∧
    ((fullReview.expected f l j w t).2 = .undetermined ↔
      (j = .undetermined ∧ (w ≠ .established ∨ t ≠ .established)) ∨
      (j = .established ∧ w ≠ .negated ∧ t ≠ .negated ∧
        (w = .undetermined ∨ t = .undetermined))) := by
  rw [show (fullReview.expected f l j w t).2 = j.and (w.and t).not from rfl]
  cases j <;> cases w <;> cases t <;> decide

theorem appeal_joint_review (f l w t : FactStatus) :
    ((fullReview.expected f l .established w t).1 = .established ↔
      f = .established ∧ l = .established) ∧
    ((fullReview.expected f l .established w t).2 = .negated ↔
      w = .established ∧ t = .established) := by
  constructor
  · exact and_eq_established_iff f l
  · change FactStatus.and .established (w.and t).not = .negated ↔ _
    cases w <;> cases t <;> decide

@[legal_auxiliary "三值析取的一般真值表，供多个条款的证明复用。"]
private theorem eitherEstablished (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_model, legal_non_action] inductive HearingGround where
  | material | death | protested | other
  deriving DecidableEq, Repr

@[legal_model] def hearingGrounds : LegalModel (List HearingGround) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1.1"
        "被告人、自诉人及其法定代理人对第一审认定的事实、证据提出异议，可能影响定罪量刑的上诉案件"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1.2"
        "被告人被判处死刑的上诉案件", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1.3"
        "人民检察院抗诉的案件", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1.4"
        "其他应当开庭审理的案件", .relatedProvision, "第4项。"⟩]
     conclusion := "第四项须有其他应开庭依据。"
     scopeNote := "仅列本处明示范围，不推定个案事实。" },
   [.material, .death, .protested, .other]⟩

@[legal_model] def hearingGroundsTerms : LegalModel.EnumerationMapping hearingGrounds where
  entries := [("被告人、自诉人及其法定代理人对第一审认定的事实、证据提出异议，可能影响定罪量刑的上诉案件", [.material]),
    ("被告人被判处死刑的上诉案件", [.death]),
    ("人民检察院抗诉的案件", [.protested]),
    ("其他应当开庭审理的案件", [.other])]
  termsPresent := by decide +kernel
  distinctTerms := by decide +kernel

@[legal_model] def panel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1"
        "第二审人民法院对于下列案件，应当组成合议庭，开庭审理："
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1.1"
        "被告人、自诉人及其法定代理人对第一审认定的事实、证据提出异议，可能影响定罪量刑的上诉案件", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1.2"
        "被告人被判处死刑的上诉案件", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1.3"
        "人民检察院抗诉的案件", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 234 "1.4"
        "其他应当开庭审理的案件", .relatedProvision, "第4项。"⟩,
       ⟨⟨⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释",
           "2021-03-01", 394, "1"⟩,
        "对上诉、抗诉案件，第二审人民法院经审查，认为原判事实不清、证据不足，或者具有刑事诉讼法第二百三十八条规定的违反法定诉讼程序情形，需要发回重新审判的，可以不开庭审理。"⟩, .authoritativeInterpretation, "另查发回时的不开庭许可。"⟩]
     conclusion := "异议与可能影响须指同一异议。前两项要求有上诉，抗诉独立触发。"
     scopeNote := "只判本款合议庭开庭事由。另有可以不开庭的依据时仍须另查。"
     externalFacts := ["有上诉、列名主体就一审事实或证据异议、可能影响定罪量刑、被告人被判死刑、检察院抗诉、其他应开庭事由。"] },
   fun appealed objection impact death protested other =>
     (hearingGrounds.expected.map fun
       | .material => appealed.and (objection.and impact)
       | .death => appealed.and death
       | .protested => protested
       | .other => other).foldr FactStatus.or .negated⟩

theorem appeal_panel_grounds (a o i d p x : FactStatus) :
    panel.expected a o i d p x = .established ↔
      (a = .established ∧ o = .established ∧ i = .established) ∨
      (a = .established ∧ d = .established) ∨ p = .established ∨ x = .established := by
  simp [panel, hearingGrounds, eitherEstablished, and_eq_established_iff]

theorem appeal_unresolved_hearing (o i : FactStatus) :
    panel.expected .established o i .negated .negated .undetermined = .undetermined ↔
      ¬ (o = .established ∧ i = .established) := by
  cases o <;> cases i <;> decide

/-- 以同案辩方上诉为背景。两个输出依次为二审禁令、若发回重审时的原审禁令。 -/
@[legal_model] def noIncrease :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 237 "1"
        "第二审人民法院审理被告人或者他的法定代理人、辩护人、近亲属上诉的案件，不得加重被告人的刑罚。第二审人民法院发回原审人民法院重新审判的案件，除有新的犯罪事实，人民检察院补充起诉的以外，原审人民法院也不得加重被告人的刑罚。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 237 "2"
        "人民检察院提出抗诉或者自诉人提出上诉的，不受前款规定的限制。", .relatedProvision, "两阶段的共同例外。"⟩,
       ⟨⟨⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释",
           "2021-03-01", 402, "1"⟩,
        "人民检察院只对部分被告人的判决提出抗诉，或者自诉人只对部分被告人的判决提出上诉的，第二审人民法院不得对其他同案被告人加重刑罚。"⟩, .authoritativeInterpretation, "抗诉及自诉人上诉范围按人判断。"⟩,
       ⟨⟨⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释",
           "2021-03-01", 403, "1"⟩,
        "除有新的犯罪事实且人民检察院补充起诉的以外，原审人民法院不得加重被告人的刑罚。"⟩, .authoritativeInterpretation, "重审例外要求两项并存。"⟩]
     conclusion := "按被告人分别查二审与发回后原审的禁令。抗诉或自诉人上诉排除限制，重审另查新事实和补充起诉。"
     scopeNote := "仅查本条禁令，不推导加刑许可。未确认辩方上诉且无明确例外时不作判断。"
     externalFacts := ["被告人或其法定代理人、辩护人、近亲属上诉，针对该人的抗诉、自诉人上诉，新的犯罪事实及相应补充起诉。"] },
   fun defense protested privateAppeal fresh supplement =>
     let opposed := protested.or privateAppeal
     let bar := (if defense = .established then established else undetermined).and opposed.not
     (bar, bar.and (fresh.and supplement).not)⟩

theorem appeal_bars_by_stage (p s n b : FactStatus) :
    ((noIncrease.expected .established p s n b).1 = .established ↔
      p = .negated ∧ s = .negated) ∧
    ((noIncrease.expected .established p s n b).2 = .established ↔
      (p = .negated ∧ s = .negated) ∧ (n = .negated ∨ b = .negated)) := by
  have h : (p.or s).not = .established ↔ p = .negated ∧ s = .negated := by
    cases p <;> cases s <;> decide
  have k : (n.and b).not = .established ↔ n = .negated ∨ b = .negated := by
    cases n <;> cases b <;> decide
  simp [noIncrease, established_and, and_eq_established_iff, h, k]

theorem appeal_exception_scope (d n b : FactStatus) :
    noIncrease.expected d .established .negated n b = (.negated, .negated) ∧
    noIncrease.expected d .negated .established n b = (.negated, .negated) ∧
    noIncrease.expected .established .negated .negated .established .established =
      (.established, .negated) := by
  cases d <;> cases n <;> cases b <;> decide

@[legal_model, legal_non_action] inductive RemandGround where
  | publicTrial | recusal | rights | composition | other
  deriving DecidableEq, Repr

@[legal_model] def remandGrounds : LegalModel (List RemandGround) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.1"
        "违反本法有关公开审判的规定的"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.2"
        "违反回避制度的", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.3"
        "剥夺或者限制了当事人的法定诉讼权利，可能影响公正审判的", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.4"
        "审判组织的组成不合法的", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.5"
        "其他违反法律规定的诉讼程序，可能影响公正审判的", .relatedProvision, "第5项。"⟩]
     conclusion := "第三、五项各自保留公正审判影响条件。"
     scopeNote := "仅列本处明示范围，不推定个案事实。" },
   [.publicTrial, .recusal, .rights, .composition, .other]⟩

@[legal_model] def remandGroundsTerms : LegalModel.EnumerationMapping remandGrounds where
  entries := [("违反本法有关公开审判的规定的", [.publicTrial]),
    ("违反回避制度的", [.recusal]),
    ("剥夺或者限制了当事人的法定诉讼权利，可能影响公正审判的", [.rights]),
    ("审判组织的组成不合法的", [.composition]),
    ("其他违反法律规定的诉讼程序，可能影响公正审判的", [.other])]

@[legal_model] def remand :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1"
        "第二审人民法院发现第一审人民法院的审理有下列违反法律规定的诉讼程序的情形之一的，应当裁定撤销原判，发回原审人民法院重新审判："
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.1"
        "违反本法有关公开审判的规定的", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.2"
        "违反回避制度的", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.3"
        "剥夺或者限制了当事人的法定诉讼权利，可能影响公正审判的", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.4"
        "审判组织的组成不合法的", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 238 "1.5"
        "其他违反法律规定的诉讼程序，可能影响公正审判的", .relatedProvision, "第5项。"⟩]
     conclusion := "任一完整事由触发撤销原判并发回。回避等三项不另查影响。"
     scopeNote := "只查程序违法。两处可能影响分别针对相应违法。"
     externalFacts := ["违反公开审判规定、违反回避、法定诉讼权利被剥夺或限制及风险、审判组织组成违法、其他程序违法及其风险。"] },
   fun publicTrial recusal rights rightsRisk composition other otherRisk =>
     (remandGrounds.expected.map fun
       | .publicTrial => publicTrial
       | .recusal => recusal
       | .rights => rights.and rightsRisk
       | .composition => composition
       | .other => other.and otherRisk).foldr FactStatus.or .negated⟩

theorem appeal_procedural_remand (p r w i c o j : FactStatus) :
    remand.expected p r w i c o j = .established ↔
      p = .established ∨ r = .established ∨ (w = .established ∧ i = .established) ∨
      c = .established ∨ (o = .established ∧ j = .established) := by
  simp [remand, remandGrounds, eitherEstablished, and_eq_established_iff]

-- 另一违法的风险不能补足权利受限一项。
example : remand.expected .negated .negated .established .negated .negated .negated
    .established = .negated := rfl

@[legal_model] def extension :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 243 "1"
        "对于可能判处死刑的案件或者附带民事诉讼的案件，以及有本法第一百五十八条规定情形之一的，经省、自治区、直辖市高级人民法院批准或者决定，可以延长二个月"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 243 "2"
        "最高人民法院受理上诉、抗诉案件的审理期限，由最高人民法院决定。", .relatedProvision, "最高法院自定审限。"⟩]
     conclusion := "死刑可能性、附带民事诉讼、第158条情形三者取一，另须省级高院批准或决定。"
     scopeNote := "仅判普通二审首次延长许可。最高法院受理或受理法院层级不明时本式未决。"
     externalFacts := ["最高法院受理、可能判死刑、附带民事、第158条任一情形、省级高院批准、决定。"] },
   fun supreme death civil special approved decided =>
     if supreme = .negated then ((death.or civil).or special).and (approved.or decided)
     else .undetermined⟩

theorem appeal_extension_grounds (s d c k a b : FactStatus) :
    (extension.expected s d c k a b = .established ↔
      s = .negated ∧ ((d = .established ∨ c = .established) ∨ k = .established) ∧
        (a = .established ∨ b = .established)) ∧
    (s ≠ .negated → extension.expected s d c k a b = .undetermined) := by
  cases s <;> simp [extension, and_eq_established_iff, eitherEstablished]

@[legal_model] def furtherCourt : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 243 "1"
        "最高人民法院"
     methods := [.literal]
     conclusion := "特殊情况再延长的报请对象复用最高人民法院身份。"
     scopeNote := "只查报请对象。" },
   [supremeCourtOrgId]⟩

@[legal_model] def furtherCourtTerms : LegalModel.EnumerationMapping furtherCourt where
  entries := [("最高人民法院", [supremeCourtOrgId])]

@[legal_model, legal_organization_use] def furtherCourtRef : OrganizationReferences furtherCourtTerms :=
  ⟨fun id => some (.organization id)⟩

example : furtherCourtRef.referent supremeCourtOrgId = some (.organization supremeCourtOrgId) := rfl

@[legal_model] def furtherStep : LegalModel (FactStatus → Option OrgId → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 243 "1"
        "因特殊情况还需要延长的，报请最高人民法院批准。"
     methods := [.literal]
     conclusion := "分别判断报请义务与该报请已获指定机关批准。"
     scopeNote := "限一般二审首次延长后。没有明确的追加月数。"
     externalFacts := ["因特殊情况还需要延长、报请对象及其批准事实。"] },
   fun need recipient approval =>
     (need, need.and (match recipient with
       | none => .undetermined
       | some id => (ofBool (decide (id ∈ furtherCourt.expected))).and approval))⟩

theorem appeal_further_approval (n a : FactStatus) (id : OrgId) :
    ((furtherStep.expected n (some id) a).2 = .established ↔
      n = .established ∧ id = supremeCourtOrgId ∧ a = .established) ∧
    furtherStep.expected .established none a = (.established, .undetermined) := by
  by_cases h : id = supremeCourtOrgId <;>
    simp [furtherStep, furtherCourt, and_eq_established_iff, h, established_and, ofBool]

@[legal_model] def calendar : LegalModel (FactStatus → Ymd → Option (Ymd × Ymd)) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 243 "1"
        "第二审人民法院受理上诉、抗诉案件，应当在二个月以内审结。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 243 "1"
        "可以延长二个月", .relatedProvision, "许可成立时延长段的时长。"⟩,
       ⟨.inEdition ⟨"cn_09_001", "2018-10-26"⟩ 243 "2"
        "最高人民法院受理上诉、抗诉案件的审理期限，由最高人民法院决定。", .relatedProvision, "排除自定审限。"⟩,
       ⟨⟨⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释",
           "2021-03-01", 202, "1"⟩,
        "以月计算的期间，自本月某日至下月同日为一个月;期限起算日为本月最后一日的，至下月最后一日为一个月;下月同日不存在的，自本月某日至下月最后一日为一个月"⟩, .authoritativeInterpretation, "对应日与月末条件重合时并列计算，未采定其先后。"⟩]
     conclusion := "通常段和获准延长段各从该段基准日加二个公历月。并列对应日优先和月末优先的计算值。"
     scopeNote := "只给单段候选末日。延长须先核准，不推定自动延长。"
     externalFacts := ["最高法院是否受理、受理日或延长段的计期基准日。"] },
   fun supreme start =>
     if supreme = .negated then
       (start.addMonthsClamped? 2).map fun target =>
         (target, if start.day = daysInMonth start.year start.month then
           { target with day := daysInMonth target.year target.month } else target)
     else none⟩

theorem appeal_calendar_none (s : FactStatus) (d : Ymd) :
    calendar.expected s d = none ↔ s ≠ .negated ∨ d.valid = false := by
  cases s <;> cases h : d.valid <;> simp [calendar, Ymd.addMonthsClamped?, h]

theorem appeal_calendar_pair (d t : Ymd) (h : d.addMonthsClamped? 2 = some t) :
    calendar.expected .negated d = some (t,
      if d.day = daysInMonth d.year d.month then
        { t with day := daysInMonth t.year t.month } else t) := by
  simp [calendar, h]

/-- 合成日历对照。两种顺序在闰年二月末也能产生不同结果。 -/
example :
    calendar.expected .negated ⟨2024, 2, 29⟩ = some (⟨2024, 4, 29⟩, ⟨2024, 4, 30⟩) ∧
    calendar.expected .negated ⟨2023, 2, 29⟩ = none := by decide

theorem appeal_month_order :
    Interpretation.DisagreeOn (fun d : Ymd => d.valid = true)
      (fun d => (calendar.expected .negated d).map Prod.fst = some ⟨2024, 4, 29⟩)
      (fun d => (calendar.expected .negated d).map Prod.snd = some ⟨2024, 4, 29⟩) := by
  exact ⟨⟨2024, 2, 29⟩, by decide, .inl ⟨by decide, by decide⟩⟩

@[legal_model] def withinTerm : LegalModel (Ymd → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ 243 "1"
        "第二审人民法院受理上诉、抗诉案件，应当在二个月以内审结。"
     methods := [.literal]
     conclusion := "以内含末日。按已核定末日的公历日序比较。"
     scopeNote := "限已进入审理期间的案件，末日由外部选定并完成必要调整。"
     externalFacts := ["核定末日、审结日序。"] },
   fun last day =>
     if last.valid then ofBool (decide (day ≤ last.toOrdinal)) else .undetermined⟩

theorem appeal_term_neighbors (t : Ymd) :
    (t.valid = true →
      withinTerm.expected t (t.toOrdinal - 1) = .established ∧
      withinTerm.expected t t.toOrdinal = .established ∧
      withinTerm.expected t (t.toOrdinal + 1) = .negated) ∧
    (t.valid = false → ∀ n, withinTerm.expected t n = .undetermined) := by
  cases h : t.valid <;> simp [withinTerm, h, ofBool, Nat.not_succ_le_self]

-- 逐一固定主引和辅引位置。
example :
    [principals.reading.source.provision,
     forms.reading.source.provision,
     delegates.reading.source.provision,
     appeal.reading.source.provision,
     civilPart.reading.source.provision,
     deprivation.reading.source.provision,
     protest.reading.source.provision,
     decisions.reading.source.provision,
     filing.reading.source.provision,
     fullReview.reading.source.provision,
     hearingGrounds.reading.source.provision,
     panel.reading.source.provision,
     noIncrease.reading.source.provision,
     remandGrounds.reading.source.provision,
     remand.reading.source.provision,
     extension.reading.source.provision,
     furtherCourt.reading.source.provision,
     furtherStep.reading.source.provision,
     calendar.reading.source.provision,
     withinTerm.reading.source.provision].map (fun p => (p.article, p.paragraph)) =
      [(227, "1"), (227, "1"), (227, "1"), (227, "1"), (227, "2"), (227, "3"),
       (228, "1"), (230, "1"), (230, "1"), (233, "1"),
       (234, "1.1"), (234, "1"), (237, "1"),
       (238, "1.1"),
       (238, "1"), (243, "1"), (243, "1"), (243, "1"), (243, "1"), (243, "1")] := rfl

example :
    fullReview.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(233, "2")] := rfl

example :
    hearingGrounds.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(234, "1.2"), (234, "1.3"), (234, "1.4")] := rfl

example :
    panel.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(234, "1.1"), (234, "1.2"), (234, "1.3"), (234, "1.4"), (394, "1")] := rfl

example :
    noIncrease.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(237, "2"), (402, "1"), (403, "1")] := rfl

example :
    remandGrounds.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(238, "1.2"), (238, "1.3"), (238, "1.4"), (238, "1.5")] := rfl

example :
    remand.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(238, "1.1"), (238, "1.2"), (238, "1.3"), (238, "1.4"), (238, "1.5")] := rfl

example :
    extension.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(243, "2")] := rfl

example :
    calendar.reading.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(243, "1"), (243, "2"), (202, "1")] := rfl

end CnLaw.Semantics.CriminalProcedure.AppealProcedure

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国工会法》中的协商、调查与参与
2021年修正，2022-01-01施行。第26、27、28、39、54、56条选段。
https://fgw.sh.gov.cn/cmsres/a5/a5f076bdd04149498bc651dec82c681b/b7ed9c73b2a91b1dec794c231775af3b.pdf

先区分调查权、必须参加和停工协商，
再核对重大事项、职工切身利益会议、妨碍参与和工作人员责任。每次限同一事项、同一轮程序。
单位未核实或不在列举内以 none 输入，不能据此推定免责。
-/

namespace CnLaw.Semantics.UnionParticipation.CollectiveRights
open CnLaw CnLaw.Organization

/-- 企业、事业单位、社会组织。仅标记本专题对应条款明列的单位。 -/
@[legal_model, legal_non_action] inductive UnitKind where
  | enterprise | institution | social
  deriving DecidableEq, Repr

@[legal_model] def investigationUnits : LegalModel (List UnitKind) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 26 "1" "企业、事业单位、社会组织"
     methods := [.literal]
     conclusion := "第26条列举三类单位，事业单位未附企业化管理限定。"
     scopeNote := "仅核本处明列范围，个案单位性质另核。" },
   [.enterprise, .institution, .social]⟩

@[legal_model] def investigationMapping : LegalModel.EnumerationMapping investigationUnits :=
  { entries := [("企业", [.enterprise]), ("事业单位", [.institution]), ("社会组织", [.social])] }

/-- 对侵权问题的调查权，与工会已就此调查时有关单位的协助义务。 -/
@[legal_model] def inquiry :
    LegalModel (Option UnitKind → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 26 "1"
        "工会有权对企业、事业单位、社会组织侵犯职工合法权益的问题进行调查，有关单位应当予以协助。"
     methods := [.literal]
     conclusion := "有侵权问题可调查；就该问题开展调查时核对有关单位的协助义务。"
     scopeNote := "不要求先证实侵权，不把有关单位限为被调查单位。"
     externalFacts := ["所涉单位性质、是否涉及侵犯职工合法权益的问题、工会是否已开展该调查。"] },
   fun unit issue investigating => match unit with
     | none => (.undetermined, .undetermined)
     | some u => if u ∈ investigationUnits.expected then (issue, issue.and investigating)
                 else (.undetermined, .undetermined)⟩

theorem cooperation_iff (u : UnitKind) (i a : FactStatus) :
    (inquiry.expected (some u) i a).2 = .established ↔ i = .established ∧ a = .established := by
  cases u <;> exact FactStatus.and_eq_established_iff i a

@[legal_model] def participation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 27 "1"
        "职工因工伤亡事故和其他严重危害职工健康问题的调查处理，必须有工会参加。"
     methods := [.literal]
     conclusion := "两类调查处理各自要求工会参加，不要求同时发生。"
     scopeNote := "限定在调查处理环节，不裁定责任。"
     externalFacts := ["是否涉及职工因工伤亡事故、是否涉及其他严重危害职工健康的问题。"] },
   fun casualty hazard => casualty.or hazard⟩

theorem participation_iff (c h : FactStatus) :
    participation.expected c h = .established ↔ c = .established ∨ h = .established := by
  cases c <;> cases h <;> decide

theorem inquiry_without_mandatory_participation (u : UnitKind) (a : FactStatus) :
    (inquiry.expected (some u) .established a).1 = .established ∧
    participation.expected .negated .negated = .negated := by
  cases u <;> exact ⟨rfl, rfl⟩

@[legal_model] def stoppageUnits : LegalModel (List UnitKind) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 28 "1" "企业、事业单位、社会组织"
     methods := [.literal]
     conclusion := "第28条列举三类单位，事业单位未附企业化管理限定。"
     scopeNote := "仅核本处明列范围，个案单位性质另核。" },
   [.enterprise, .institution, .social]⟩

@[legal_model] def stoppageMapping : LegalModel.EnumerationMapping stoppageUnits :=
  { entries := [("企业", [.enterprise]), ("事业单位", [.institution]), ("社会组织", [.social])] }

/-- 第一项为工会协商义务，第二项为单位对所查职工要求的解决义务。 -/
@[legal_model] def stoppage :
    LegalModel (Option UnitKind → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 28 "1"
        "企业、事业单位、社会组织发生停工、怠工事件，工会应当代表职工同企业、事业单位、社会组织或者有关方面协商，反映职工的意见和要求并提出解决意见。对于职工的合理要求，企业、事业单位、社会组织应当予以解决。"
     methods := [.literal]
     conclusion := "发生任一事件即触发工会代表职工协商的义务，具体要求是否合理只影响单位解决义务。"
     scopeNote := "仅查触发条件，不判断实际履行或事件是否合法。"
     externalFacts := ["单位类别、是否发生停工、是否发生怠工、所查要求是否合理。"] },
   fun unit stopped slowed reasonable => match unit with
     | none => (.undetermined, .undetermined)
     | some u => if u ∈ stoppageUnits.expected then
                   let event := stopped.or slowed
                   (event, event.and reasonable)
                 else (.undetermined, .undetermined)⟩

theorem resolution_iff (u : UnitKind) (s l r : FactStatus) :
    (stoppage.expected (some u) s l r).2 = .established ↔
      (s = .established ∨ l = .established) ∧ r = .established := by
  have hu : u ∈ stoppageUnits.expected := by cases u <;> decide
  simp only [stoppage, hu, ↓reduceIte, FactStatus.and_eq_established_iff]
  cases s <;> cases l <;> cases r <;> decide

theorem pending_demand (u : UnitKind) (s : FactStatus) :
    stoppage.expected (some u) s .established .undetermined =
      (.established, .undetermined) ∧
    stoppage.expected (some u) .established s .negated =
      (.established, .negated) := by
  cases u <;> cases s <;> decide

@[legal_model] def managementUnits : LegalModel (List UnitKind) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 39 "1" "企业、事业单位、社会组织"
     methods := [.literal]
     conclusion := "第39条列举三类单位，事业单位未附企业化管理限定。"
     scopeNote := "仅核本处明列范围，个案单位性质另核。" },
   [.enterprise, .institution, .social]⟩

@[legal_model] def managementMapping : LegalModel.EnumerationMapping managementUnits :=
  { entries := [("企业", [.enterprise]), ("事业单位", [.institution]), ("社会组织", [.social])] }

/-- 职工切身利益议题的明列示例，未列议题另核。 -/
@[legal_model, legal_non_action] inductive Topic where
  | pay | benefits | safety | hours | leave | womenProtection | insurance
  deriving DecidableEq, Repr

@[legal_model] def topics : LegalModel (List Topic) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 39 "1"
        "工资、福利、劳动安全卫生、工作时间、休息休假、女职工保护和社会保险"
     methods := [.literal]
     conclusion := "七类议题仅为明列部分。"
     scopeNote := "等字后的切身利益标准另用于核定其他议题。" },
   [.pay, .benefits, .safety, .hours, .leave, .womenProtection, .insurance]⟩

@[legal_model] def topicsMapping : LegalModel.EnumerationMapping topics :=
  { entries := [("工资", [.pay]), ("福利", [.benefits]), ("劳动安全卫生", [.safety]),
                ("工作时间", [.hours]), ("休息休假", [.leave]), ("女职工保护", [.womenProtection]),
                ("社会保险", [.insurance])] }

/-- 两项分别为听取意见、工会代表参会。议题有明列归类时用左支，
否则传入对该议题涉及职工切身利益的核定结果，材料不足时传未决。 -/
@[legal_model] def management :
    LegalModel (Option UnitKind → FactStatus → FactStatus → (Topic ⊕ FactStatus) →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 39 "1"
        "企业、事业单位、社会组织研究经营管理和发展的重大问题应当听取工会的意见；召开会议讨论有关工资、福利、劳动安全卫生、工作时间、休息休假、女职工保护和社会保险等涉及职工切身利益的问题，必须有工会代表参加。"
     methods := [.literal]
     conclusion := "重大问题触发听取意见；开会讨论切身利益问题触发代表参加，两者可并存。"
     scopeNote := "明列议题按已核定属于职工切身利益事项输入，不按关键词匹配。"
     externalFacts := ["单位类别、研究经营管理和发展重大问题、开会讨论、明列归类或其他议题的切身利益判断。"] },
   fun unit major meeting topic => match unit with
     | none => (.undetermined, .undetermined)
     | some u => if u ∈ managementUnits.expected then
                   let interest := match topic with
                     | .inl t => .ofBool (decide (t ∈ topics.expected))
                     | .inr other => other
                   (major, meeting.and interest)
                 else (.undetermined, .undetermined)⟩

theorem listed_meeting (u : UnitKind) (t : Topic) (m a : FactStatus) :
    management.expected (some u) m a (.inl t) = (m, a) := by
  have ht : t ∈ topics.expected := by cases t <;> decide
  have hu : u ∈ managementUnits.expected := by cases u <;> decide
  cases a <;> simp [management, ht, hu] <;> rfl

theorem other_meeting (u : UnitKind) (m a r : FactStatus) :
    (management.expected (some u) m a (.inr r)).2 = .established ↔
      a = .established ∧ r = .established := by
  cases u <;> exact FactStatus.and_eq_established_iff a r

theorem hearing_without_attendance (u : UnitKind) (t : Topic ⊕ FactStatus) :
    management.expected (some u) .established .negated t = (.established, .negated) := by
  cases u <;> rfl

theorem unknown_unit (a b c : FactStatus) (t : Topic ⊕ FactStatus) :
    inquiry.expected none a b = (.undetermined, .undetermined) ∧
    stoppage.expected none a b c = (.undetermined, .undetermined) ∧
    management.expected none a b t = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 仅核第（四）项事由，违反本法及主管机关等统领条件另核。 -/
@[legal_model] def refusal : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 54 "1.4"
        "（四）无正当理由拒绝进行平等协商的。"
     methods := [.literal]
     conclusion := "须有拒绝平等协商的事实，且正当理由已被否定。"
     scopeNote := "只核该项，不从协商不成推定拒绝，也不直接给出处罚。"
     externalFacts := ["是否拒绝平等协商、是否有正当理由。"] },
   fun refused justified => refused.and justified.not⟩

theorem refusal_iff (r j : FactStatus) :
    refusal.expected r j = .established ↔ r = .established ∧ j = .negated := by
  cases r <;> cases j <;> decide

/-- 妨碍参加调查处理与一般不协助分开核实。 -/
@[legal_model] def obstruction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 54 "1.3"
        "（三）妨碍工会参加职工因工伤亡事故以及其他侵犯职工合法权益问题的调查处理的；"
     methods := [.literal]
     conclusion := "任一类问题的调查处理中，另须有妨碍工会参加的事实。"
     scopeNote := "只核第（三）项，不把第27条的严重健康危害限定移入本项。"
     externalFacts := ["职工因工伤亡事故、其他侵犯职工合法权益问题、是否妨碍工会参加调查处理。"] },
   fun casualty infringement blocked => (casualty.or infringement).and blocked⟩

theorem obstruction_iff (c i b : FactStatus) :
    obstruction.expected c i b = .established ↔
      (c = .established ∨ i = .established) ∧ b = .established := by
  cases c <;> cases i <;> cases b <;> decide

/-- 非伤亡、非严重健康危害的其他侵权调查也可能符合第（三）项。 -/
theorem other_infringement (b : FactStatus) :
    participation.expected .negated .negated = .negated ∧
    obstruction.expected .negated .established b = b := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- 责令改正或处分的共同条件、依章罢免条件和赔偿条件分列。 -/
@[legal_model] structure StaffResult where
  disciplineBasis : FactStatus
  removal : FactStatus
  compensation : FactStatus
  deriving DecidableEq

@[legal_model] def staff :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      StaffResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_006", "2022-01-01"⟩ 56 "1"
        "工会工作人员违反本法规定，损害职工或者工会权益的，由同级工会或者上级工会责令改正，或者予以处分；情节严重的，依照《中国工会章程》予以罢免；造成损失的，应当承担赔偿责任；"
     methods := [.literal]
     conclusion := "按同一违法损害行为读取后续分句，情节严重与造成损失分别追加，不互为前提。"
     scopeNote := "仅核工会工作人员。未核实或主体不符时不作判断，不选择处分方式、计算赔偿或判断犯罪。"
     externalFacts := ["工作人员身份、违反本法、损害职工权益、损害工会权益、情节严重、该行为造成损失。"] },
   fun actor violation worker union serious loss =>
     if actor = .established then
       let basis := violation.and (worker.or union)
       ⟨basis, basis.and serious, basis.and loss⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem staff_basis_iff (a v w u s l : FactStatus) :
    (staff.expected a v w u s l).disciplineBasis = .established ↔
      a = .established ∧ v = .established ∧ (w = .established ∨ u = .established) := by
  have either : w.or u = .established ↔ w = .established ∨ u = .established := by
    cases w <;> cases u <;> decide
  cases a <;> simp [staff, FactStatus.and_eq_established_iff, either]

theorem staff_outside (a v w u s l : FactStatus) (ha : a ≠ .established) :
    staff.expected a v w u s l = ⟨.undetermined, .undetermined, .undetermined⟩ := by
  simp [staff, ha]

theorem independent_consequences (s l : FactStatus) :
    staff.expected .established .established .negated .established s l =
      ⟨.established, s, l⟩ ∧
    staff.expected .established .established .established .negated s l =
      ⟨.established, s, l⟩ := by
  cases s <;> cases l <;> exact ⟨rfl, rfl⟩

theorem violation_needed (w u s l : FactStatus) :
    staff.expected .established .negated w u s l = ⟨.negated, .negated, .negated⟩ := by rfl

example : refusal.expected .established .undetermined = .undetermined := by rfl
example : management.expected (some .enterprise) .negated .established (.inr .undetermined) =
    (.negated, .undetermined) := by rfl

-- 同一主体词组在多处出现，回归检查各次绑定的条号及款项，防止串引。
example :
    [investigationUnits.reading.source, inquiry.reading.source, participation.reading.source,
     stoppageUnits.reading.source, stoppage.reading.source, managementUnits.reading.source,
     topics.reading.source, management.reading.source, refusal.reading.source,
     obstruction.reading.source, staff.reading.source].map
        (fun s => (s.provision.article, s.provision.paragraph)) =
    [(26, "1"), (26, "1"), (27, "1"), (28, "1"), (28, "1"), (39, "1"), (39, "1"),
     (39, "1"), (54, "1.4"), (54, "1.3"), (56, "1")] := by rfl

end CnLaw.Semantics.UnionParticipation.CollectiveRights

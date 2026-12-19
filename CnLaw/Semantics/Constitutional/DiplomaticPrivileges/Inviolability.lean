import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》中的不受侵犯与行李查验
1986-09-05 公布施行。https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276664.shtml
第4、6、10条区分进入馆舍、接触文件和处理邮袋。第12、13条联读第21条，
第18条另核私人行李。只判断条例各路径，第26、27条的个案调整另查。
同一行为、人员和物件逐项核定。事实不明或证据冲突用未定，主体越界不作许可判断。
-/
namespace CnLaw.Semantics.DiplomaticPrivileges.Inviolability
open CnLaw CnLaw.Organization

/-- 纯三值运算，适用范围未确认时不输出范围内的结论。 -/
@[legal_auxiliary "通用三值事实的条件投影"] def withinScope (scope value : FactStatus) : FactStatus :=
  if scope = .established then value else .undetermined

@[legal_auxiliary "三值析取的真值表"] private theorem eitherYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 已拟进入同一处所。分别返回馆舍不受侵犯的依据、工作人员进入的同意要件。 -/
@[legal_model] def missionEntry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 4 "1"
       "使馆馆舍不受侵犯。中国国家工作人员进入使馆馆舍，须经使馆馆长或者其授权人员的同意。"
     methods := [.literal]
     conclusion := "任一有权人同意即满足进入的同意要件，不解除馆舍的不受侵犯。"
     scopeNote := "第二项只评价中国国家工作人员进入使馆馆舍，不授予搜查权。"
     externalFacts := ["馆舍性质、国家工作人员身份、进入前馆长同意、经其授权者同意。"] },
   fun premises official head delegate =>
     (premises, withinScope (premises.and official) (head.or delegate))⟩

/-- 馆舍保护始终与馆舍资格同值，不受进入者身份或两路同意状态影响。 -/
theorem mission_entry_protection_eq_premises (p o h d : FactStatus) :
    (missionEntry.expected p o h d).1 = p := rfl

-- 馆长同意、授权人员明确不同意时，若将第一项改为否定，就会违反上述投影等式。
example : missionEntry.expected .established .established .established .negated =
    (.established, .established) := rfl

theorem mission_entry_consent_iff (p o h d : FactStatus) :
    (missionEntry.expected p o h d).2 = .established ↔
      (p = .established ∧ o = .established) ∧ (h = .established ∨ d = .established) := by
  cases p <;> cases o <;> cases h <;> cases d <;> decide

theorem mission_entry_missing_authority (h d : FactStatus) :
    (missionEntry.expected .established .established h d).2 = .negated ↔
      h = .negated ∧ d = .negated := FactStatus.or_eq_negated_iff h d

theorem mission_entry_outside_scope (p o h d : FactStatus)
    (hs : p ≠ .established ∨ o ≠ .established) :
    (missionEntry.expected p o h d).2 = .undetermined := by
  cases p <;> cases o <;> first | rfl | simp at hs

/-- 对同一物件分别核实归属，档案与文件可以重合。 -/
@[legal_model, legal_non_action] inductive RecordKind where
  | archive
  | document
  deriving DecidableEq, Repr

@[legal_model] def recordKinds : LegalModel (List RecordKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 6 "1" "使馆的档案和文件"
     methods := [.literal]
     conclusion := "使馆归属同时限定两类客体。"
     scopeNote := "只列本条保护对象。" }, [.archive, .document]⟩

@[legal_model] def recordTerms : LegalModel.EnumerationMapping recordKinds :=
  { entries := [("档案", [.archive]), ("文件", [.document])] }

/-- 判断第6条或第10条第1款是否给出不受侵犯的依据。 -/
@[legal_model] def protectedRecord : LegalModel ((RecordKind → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 6 "1" "使馆的档案和文件不受侵犯。"
     methods := [.literal, .systematic]
     conclusion := "任一类别即可独立提供保护依据，无须同时是来往公文。"
     supporting := [⟨.inEdition ⟨"cn_02_011", "1986-09-05"⟩ 10 "1"
       "使馆来往的公文不受侵犯。", .relatedProvision, "来往公文独立受保护。"⟩]
     scopeNote := "不以所在地点或获准进入为条件。否定仅表示两处依据均未命中。"
     externalFacts := ["是否为使馆档案、使馆文件或使馆来往公文。"] },
   fun kind correspondence => recordKinds.expected.foldr (fun k r => (kind k).or r) correspondence⟩

theorem mission_record_basis_iff (k : RecordKind → FactStatus) (c : FactStatus) :
    protectedRecord.expected k c = .established ↔
      k .archive = .established ∨ k .document = .established ∨ c = .established := by
  simp only [protectedRecord, recordKinds, List.foldr, eitherYes]

/-- 进入同意与物件保护可以同时成立。 -/
theorem mission_consent_preserves_records (h c : FactStatus) (k : RecordKind → FactStatus)
    (hk : k .archive = .established) :
    missionEntry.expected .established .established h .established = (.established, .established) ∧
    protectedRecord.expected k c = .established := by
  exact ⟨by cases h <;> rfl, (mission_record_basis_iff k c).2 (.inl hk)⟩

/-- 对拟开拆、扣留的行为分别取证，输出是否触及禁令。 -/
@[legal_model] def bagInterference : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 10 "2" "外交邮袋不得开拆或者扣留。"
     methods := [.literal]
     conclusion := "外交邮袋一经确认，开拆和扣留任一行为均在禁止之列。"
     scopeNote := "邮袋资格有争议时不推断可开拆。"
     externalFacts := ["外交邮袋资格、开拆、扣留。"] },
   fun bag opening detention => withinScope bag (opening.or detention)⟩

theorem diplomatic_bag_prohibition_iff (b o d : FactStatus) :
    bagInterference.expected b o d = .established ↔
      b = .established ∧ (o = .established ∨ d = .established) := by
  cases b <;> simp [bagInterference, withinScope, eitherYes]

/-- 每件物品可分别核实两种属性。 -/
@[legal_model, legal_non_action] inductive BagContent where
  | diplomaticDocument
  | officialSupply
  deriving DecidableEq, Repr

@[legal_model] def allowedContents : LegalModel (List BagContent) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 10 "3" "外交文件或者公务用品"
     methods := [.literal]
     conclusion := "每件物品属于任一类即可。"
     scopeNote := "只列邮袋内允许装载的物品。" }, [.diplomaticDocument, .officialSupply]⟩

@[legal_model] def contentTerms : LegalModel.EnumerationMapping allowedContents :=
  { entries := [("外交文件", [.diplomaticDocument]), ("公务用品", [.officialSupply])] }

/-- 清单不全时，已发现违规仍可否定合规，未发现违规不足以肯定合规。 -/
@[legal_model] def bagCompliance : LegalModel (List (BagContent → FactStatus) → FactStatus →
    FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 10 "3"
       "外交邮袋以装载外交文件或者公务用品为限，应予加封并附有可资识别的外部标记。"
     methods := [.literal]
     conclusion := "逐件核实装载限制，并查加封与标记。"
     scopeNote := "核查合规，不判断邮袋资格或授权开拆取证。"
     assumptions := ["清单完整性只影响证据充分性，未列物品的性质未定。"]
     externalFacts := ["各物品性质、清单是否完整、是否加封、外部标记是否可识别。"] },
   fun items complete sealedBag mark =>
     let checked := FactStatus.all (items.map fun item =>
       allowedContents.expected.foldr (fun k r => (item k).or r) .negated)
     (checked.and (withinScope complete .established)).and (sealedBag.and mark)⟩

theorem diplomatic_bag_compliance_iff (xs : List (BagContent → FactStatus)) (c s m : FactStatus) :
    bagCompliance.expected xs c s m = .established ↔
      ((∀ x ∈ xs, x .diplomaticDocument = .established ∨ x .officialSupply = .established) ∧
       c = .established) ∧ s = .established ∧ m = .established := by
  cases c <;> simp [bagCompliance, allowedContents, withinScope, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, eitherYes]

theorem diplomatic_bag_incomplete_manifest (xs : List (BagContent → FactStatus))
    (h : bagCompliance.expected xs .established .established .established = .established) :
    bagCompliance.expected xs .negated .established .established = .undetermined := by
  simp only [bagCompliance, withinScope, ite_eq_left, FactStatus.and_established] at h
  simp [bagCompliance, withinScope, h, FactStatus.and_established, FactStatus.established_and]

theorem diplomatic_bag_status_unresolved (b o d : FactStatus) (hb : b ≠ .established) :
    bagInterference.expected b o d = .undetermined := by simp [bagInterference, withinScope, hb]

/-- 同一外交代表、同一被追究行为。两项特殊身份同时为真表示证据冲突。 -/
@[legal_model] structure AgentFacts where
  diplomat : FactStatus
  chinese : FactStatus
  foreignPermanentResident : FactStatus
  officialAct : FactStatus

/-- 仅计算第21条对不受侵犯的限制，不据否定结果授权采取措施。 -/
@[legal_model] def personalScope : LegalModel (AgentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 21 "1"
       "外交代表如果是中国公民或者获得在中国永久居留资格的外国人，仅就其执行公务的行为，享有管辖豁免和不受侵犯。"
     methods := [.literal]
     conclusion := "两类特殊身份任一成立即受公务限制。公务行为本身不受此限制排除。"
     scopeNote := "仅核不受侵犯的行为范围，不推及税收、查验或管辖结论。"
     externalFacts := ["外交代表资格、中国国籍、获中国永久居留资格的外国人身份、行为公务性。"] },
   fun a => withinScope a.diplomat
     (if a.chinese.and a.foreignPermanentResident = .established then .undetermined
      else a.officialAct.or (a.chinese.or a.foreignPermanentResident).not)⟩

theorem diplomatic_official_limit (c r f : FactStatus) :
    personalScope.expected ⟨.established, c, r, f⟩ = .established ↔
      ¬ (c = .established ∧ r = .established) ∧
      (f = .established ∨ c = .negated ∧ r = .negated) := by
  cases c <;> cases r <;> cases f <;> decide

theorem diplomatic_status_conflict (f : FactStatus) :
    personalScope.expected ⟨.established, .established, .established, f⟩ = .undetermined := rfl

/-- 输出人身不受侵犯的适用状态及拟议逮捕或拘留是否触及本条。 -/
@[legal_model] def personalProtection : LegalModel (AgentFacts → FactStatus → FactStatus →
    FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 12 "1"
       "外交代表人身不受侵犯，不受逮捕或者拘留。"
     methods := [.literal, .systematic]
     supporting := [⟨personalScope.reading.source, .relatedProvision, "特殊身份按所涉行为核定。"⟩]
     conclusion := "逮捕或拘留各自足以触及适用中的禁令。"
     scopeNote := "第二项只核两种措施，不穷尽人身侵犯。"
     externalFacts := ["所涉人员与行为、是否拟逮捕、是否拟拘留。"] },
   fun a arrest detention =>
     let scope := personalScope.expected a
     (scope, withinScope a.diplomat (scope.and (arrest.or detention)))⟩

theorem diplomatic_restraint_iff (a : AgentFacts) (x y : FactStatus) :
    (personalProtection.expected a x y).2 = .established ↔
      a.diplomat = .established ∧ personalScope.expected a = .established ∧
      (x = .established ∨ y = .established) := by
  cases h : a.diplomat <;>
    simp [personalProtection, withinScope, h, FactStatus.and_eq_established_iff, eitherYes]

/-- 同一行为涉及的寓所与财产分别判断。第14条例外须在外部另行核定。 -/
@[legal_model] def residenceAndProperty : LegalModel (AgentFacts → FactStatus → FactStatus →
    FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 13 "1"
       "外交代表的寓所不受侵犯，并受保护。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_011", "1986-09-05"⟩ 13 "2"
         "外交代表的财产不受侵犯，但第十四条另有规定的除外。", .relatedProvision, "但书只随财产句。"⟩,
       ⟨personalScope.reading.source, .relatedProvision, "核所涉行为的不受侵犯范围。"⟩]
     conclusion := "分别核寓所、财产不受侵犯，财产另须排除转引例外。"
     scopeNote := "两个对象分别输入，不把财产例外扩及寓所，不计算积极保护措施。"
     externalFacts := ["代表及所涉行为、其寓所、其财产、第14条另有规定是否适用于该财产。"] },
   fun a home property exception =>
     let scope := personalScope.expected a
     (withinScope home scope, withinScope (a.diplomat.and property) (scope.and exception.not))⟩

theorem diplomatic_property_only_exception (a : AgentFacts)
    (ha : a.diplomat = .established) (hs : personalScope.expected a = .established)
    (e : FactStatus) :
    residenceAndProperty.expected a .established .established e = (.established, e.not) := by
  simp only [residenceAndProperty, ha, hs, FactStatus.established_and]
  rfl

theorem diplomatic_special_private_act (x y e : FactStatus) :
    let a : AgentFacts := ⟨.established, .negated, .established, .negated⟩
    personalProtection.expected a x y = (.negated, .negated) ∧
    residenceAndProperty.expected a .established .established e = (.negated, .negated) := by
  exact ⟨rfl, rfl⟩

theorem diplomatic_unconfirmed_agent (a : AgentFacts) (h : a.diplomat ≠ .established)
    (x y home property e : FactStatus) :
    personalProtection.expected a x y = (.undetermined, .undetermined) ∧
    residenceAndProperty.expected a home property e = (.undetermined, .undetermined) := by
  cases home <;> simp [personalProtection, residenceAndProperty, personalScope, withinScope, h,
    FactStatus.and_eq_established_iff]

/-- 每一项均表示有关机关有重大理由推定行李内含该类物品。 -/
@[legal_model, legal_non_action] inductive BaggageGround where
  | outsideExemption
  | prohibitedImport
  | prohibitedExport
  | quarantine
  deriving DecidableEq, Repr

@[legal_model] def baggageGrounds : LegalModel (List BaggageGround) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 18 "2"
       "不属于前款规定免税的物品或者中国法律和政府规定禁止运进、运出或者检疫法规规定管制的物品"
     methods := [.literal]
     conclusion := "禁止运进与禁止运出分别核实，检疫管制独立成项。"
     scopeNote := "只列推定的对象，免税范围须按前款及有关规定查明。" },
   [.outsideExemption, .prohibitedImport, .prohibitedExport, .quarantine]⟩

@[legal_model] def baggageTerms : LegalModel.EnumerationMapping baggageGrounds :=
  { entries := [("不属于前款规定免税的物品", [.outsideExemption]),
      ("中国法律和政府规定禁止运进、运出", [.prohibitedImport, .prohibitedExport]),
      ("检疫法规规定管制的物品", [.quarantine])] }

/-- 第一项为免验是否仍适用，第二项为当场能否依该款查验。 -/
@[legal_model] def inspection : LegalModel (FactStatus → FactStatus → (BaggageGround → FactStatus) →
    FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 18 "2"
       "外交代表的私人行李免受查验，但中国有关机关有重大理由推定其中装有不属于前款规定免税的物品或者中国法律和政府规定禁止运进、运出或者检疫法规规定管制的物品的，可以查验。查验时，须有外交代表或者其授权人员在场。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_02_011", "1986-09-05"⟩ 18 "1"
       "使馆运进的公务用品、外交代表运进的自用物品，按照中国政府的有关规定免纳关税和其他捐税。",
       .relatedProvision, "仅限定前款免税的指向。"⟩]
     conclusion := "任一重大理由触发例外，实施查验另须外交代表或其授权人员在场。"
     scopeNote := "只核中国有关机关对适用本款的外交代表私人行李的查验，不推定必须查验。"
     externalFacts := ["行李及代表资格、机关权限、各类重大理由、本人及经授权者在场。"] },
   fun luggage authority reasons agent delegate =>
     let scope := luggage.and authority
     let basis := baggageGrounds.expected.foldr (fun k r => (reasons k).or r) .negated
     (withinScope scope basis.not, withinScope scope (basis.and (agent.or delegate)))⟩

theorem diplomatic_inspection_iff (l a : FactStatus) (g : BaggageGround → FactStatus)
    (p d : FactStatus) :
    (inspection.expected l a g p d).2 = .established ↔
      (l = .established ∧ a = .established) ∧
      (g .outsideExemption = .established ∨ g .prohibitedImport = .established ∨
       g .prohibitedExport = .established ∨ g .quarantine = .established) ∧
      (p = .established ∨ d = .established) := by
  cases l <;> cases a <;>
    simp [inspection, baggageGrounds, withinScope, FactStatus.and_eq_established_iff, eitherYes]

theorem diplomatic_exemption_iff (g : BaggageGround → FactStatus) (p d : FactStatus) :
    (inspection.expected .established .established g p d).1 = .established ↔
      g .outsideExemption = .negated ∧ g .prohibitedImport = .negated ∧
      g .prohibitedExport = .negated ∧ g .quarantine = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [inspection, withinScope, baggageGrounds, FactStatus.established_and, neg, FactStatus.or_eq_negated_iff]

theorem diplomatic_inspection_scope (l a : FactStatus) (g : BaggageGround → FactStatus)
    (p d : FactStatus) (h : l ≠ .established ∨ a ≠ .established) :
    inspection.expected l a g p d = (.undetermined, .undetermined) := by
  have hn : l.and a ≠ .established := fun he =>
    h.elim (· (FactStatus.and_eq_established_iff l a |>.mp he).1)
      (· (FactStatus.and_eq_established_iff l a |>.mp he).2)
  simp [inspection, withinScope, hn]

/-- 只有检疫管制这一可能事由时，重大理由和在场事实的未知分别传递。 -/
theorem diplomatic_quarantine_presence (q d : FactStatus) :
    let g : BaggageGround → FactStatus := fun k => if k = .quarantine then q else .negated
    inspection.expected .established .established g .negated d = (q.not, q.and d) := by
  cases q <;> cases d <;> decide

/-- 合成对照。两件不同物品，私人行李的查验依据不能移作开拆邮袋的依据。 -/
example :
    let g : BaggageGround → FactStatus := fun k => if k = .quarantine then .established else .negated
    inspection.expected .established .established g .negated .established = (.negated, .established) ∧
    bagCompliance.expected [] .undetermined .negated .established = .negated ∧
    bagInterference.expected .established .established .negated = .established := by decide

/-- 按条款顺序固定主引与各项辅引的位置。 -/
example :
    [missionEntry.reading, recordKinds.reading, protectedRecord.reading, bagInterference.reading,
     allowedContents.reading, bagCompliance.reading, personalProtection.reading, residenceAndProperty.reading,
     baggageGrounds.reading, inspection.reading, personalScope.reading].map (fun r =>
       (r.source :: r.supporting.map (·.source)).map (fun s =>
         (s.provision.article, s.provision.paragraph))) =
    [[(4,"1")], [(6,"1")], [(6,"1"), (10,"1")], [(10,"2")], [(10,"3")], [(10,"3")],
     [(12,"1"), (21,"1")], [(13,"1"), (13,"2"), (21,"1")],
     [(18,"2")], [(18,"2"), (18,"1")], [(21,"1")]] := by rfl

end CnLaw.Semantics.DiplomaticPrivileges.Inviolability

import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.LaborContract.Basic
import CnLaw.Semantics.Social.LaborContract.Editions

/-!
# 《中华人民共和国劳动合同法》订立、试用、离职竞业与经济性裁员
2012 年修正，2013-07-01 起施行。依次核查第 10、14、19、21、23、24、41 条。
限已确认属于本法的普通全日制劳动关系。自然月、年均由外部按日历核定，
不输入日期。各结果只回答所列条件，不推断合同整体效力或解除是否合法。
-/

namespace CnLaw.Semantics.Social.LaborContractFormation.Terms
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.LaborContract.Editions
open CnLaw.Semantics.LaborContract (ContractKind maxProbationMonths)

@[legal_auxiliary "三值逻辑析取成立的通用消去规则"]
private theorem orYes (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "把待核的数值比较提升到三值逻辑"]
private def checkNat (n : Option Nat) (test : Nat → Bool) : FactStatus :=
  match n with
  | none => .undetermined
  | some v => .ofBool (test v)

/-! ## 书面补签与无固定期限合同 -/

@[legal_model] def written : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 10 "2"
        "已建立劳动关系，未同时订立书面劳动合同的，应当自用工之日起一个月内订立书面劳动合同。"
     methods := [.literal]
     conclusion := "仅在未同时书面订立时核对补签期限。用工起算的一个自然月届满时仍在限内。"
     scopeNote := "只查已补签案件。未触发补签规则或不能核定适用范围时不判及时性。"
     externalFacts := ["未同时签约。自用工至补签经过的自然月数，有余数向上取整，零表示同日。"] },
   fun delayed months =>
     if delayed = .established then checkNat months (· ≤ 1) else .undetermined⟩

theorem written_window (d : FactStatus) (m : Option Nat) :
    (written.expected d m = .established ↔ d = .established ∧ ∃ n ≤ 1, m = some n) ∧
    (written.expected d m = .undetermined ↔ d ≠ .established ∨ m = none) := by
  cases d <;> cases m <;> simp [written, checkNat, FactStatus.ofBool] <;> grind

/-- 续订与试用期解除共同引用的排除事由。各输入均为独立核定的法定情形。 -/
@[legal_model] def clearGrounds : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 14 "2.3"
        "（三）连续订立二次固定期限劳动合同，且劳动者没有本法第三十九条和第四十条第一项、第二项规定的情形，续订劳动合同的。"
     methods := [.literal]
     conclusion := "没有任一列明事由才通过这一项中的排除审查。"
     scopeNote := "这里只查排除事由，不决定是否续订。"
     externalFacts := ["第39条、第40条第1项、第2项情形分别是否存在。"] },
   fun a b c => ((a.or b).or c).not⟩

@[legal_model] def tenYears : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 14 "2.1"
        "（一）劳动者在该用人单位连续工作满十年的；"
     methods := [.literal]
     conclusion := "满十年包含十周年。"
     scopeNote := "工龄合并及过渡期另核。"
     externalFacts := ["本单位连续工作已满的周年数。"] },
   fun years => checkNat years (10 ≤ ·)⟩

@[legal_model] def reform :
    LegalModel (FactStatus → FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 14 "2.2"
        "（二）用人单位初次实行劳动合同制度或者国有企业改制重新订立劳动合同时，劳动者在该用人单位连续工作满十年且距法定退休年龄不足十年的；"
     methods := [.literal, .systematic]
     conclusion := "初行制度或国企改制重订，另须同时符合工龄及距退休年限。"
     scopeNote := "不推算个人退休年龄。"
     supporting := [
       ⟨tenYears.reading.source, .relatedProvision, "两项共用同一工龄标准。"⟩]
     externalFacts := ["初行制度、国企改制重订、本单位连续工作满周年数、距法定退休年龄尚余的完整年数。"] },
   fun initial restructuring years remaining =>
     ((initial.or restructuring).and (tenYears.expected years)).and (checkNat remaining (· < 10))⟩

/-- 第2项有独立的退休距离门槛，但按同一工龄计算时必然也满足第1项。 -/
theorem reform_overlap (i r : FactStatus) (y t : Nat) :
    (reform.expected i r (some y) (some t) = .established ↔
      ((i = .established ∨ r = .established) ∧ 10 ≤ y) ∧ t < 10) ∧
    (reform.expected i r (some y) (some t) = .established →
      tenYears.expected (some y) = .established) := by
  simp only [reform, FactStatus.and_eq_established_iff, orYes]
  simp [tenYears, checkNat, FactStatus.ofBool] <;> grind

theorem uncertain_years (y : Option Nat) :
    tenYears.expected none = .undetermined ∧
    reform.expected .established .negated none (some 9) = .undetermined ∧
    (reform.expected .established .negated y none = .undetermined ↔
      ∀ n, y = some n → 10 ≤ n) := by
  cases y with
  | none => simp [reform, tenYears, checkNat] <;> decide
  | some n =>
    by_cases h : 10 ≤ n <;> simp [reform, tenYears, checkNat, h, FactStatus.ofBool] <;> decide

/-- 按同一工龄，第2项蕴含第1项。另行输出第2项，避免丢失独立核查结果。 -/
@[legal_model] def openTerm :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 14 "2"
        "有下列情形之一，劳动者提出或者同意续订、订立劳动合同的，除劳动者提出订立固定期限劳动合同外，应当订立无固定期限劳动合同"
     methods := [.literal, .systematic]
     conclusion := "按同一工龄取第1项或第3项，再查劳动者意愿和固定期限例外。第2项由 reform 另核，已被第1项涵盖。"
     scopeNote := "第3项限现行续订路径，劳动者提出或同意续订即可。首次订立不走该项。互相矛盾的意愿待核。"
     supporting := [
       ⟨tenYears.reading.source, .relatedProvision, "一般工龄路径。"⟩,
       ⟨reform.reading.source, .relatedProvision, "第二项同样要求满十年。"⟩,
       ⟨clearGrounds.reading.source, .relatedProvision, "第三项同时核续订场景和排除条件。"⟩]
     externalFacts := ["连续工龄满周年数、劳动者提出或同意订立或续订、本人提出固定期限、属于连续二次固定期限后的续订场景及三项排除事实。"] },
   fun years willing fixed twice a b c =>
     if willing = .negated ∧ fixed = .established then .undetermined
     else (willing.and fixed.not).and
       ((tenYears.expected years).or (twice.and (clearGrounds.expected a b c)))⟩

theorem open_term_iff (y : Option Nat) (w f t a b c : FactStatus) :
    openTerm.expected y w f t a b c = .established ↔
      (w = .established ∧ f = .negated) ∧
      (tenYears.expected y = .established ∨
        (t = .established ∧ (a = .negated ∧ b = .negated) ∧ c = .negated)) := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [openTerm, clearGrounds]
  split
  · grind
  simp only [FactStatus.and_eq_established_iff,
    orYes, neg, FactStatus.or_eq_negated_iff]

/-- 明确要求固定期限与意愿证据冲突必须区分，即使工龄已经达标。 -/
theorem fixed_request (a b c t : FactStatus) (y : Option Nat) :
    openTerm.expected y .negated .established t a b c = .undetermined ∧
    openTerm.expected y .established .established t a b c = .negated ∧
    openTerm.expected y .negated .negated t a b c = .negated := by
  exact ⟨rfl, rfl, rfl⟩

example : openTerm.expected none .established .negated .established
    .negated .negated .negated = .established := by decide

/-! ## 试用期限合规与解除限制 -/

@[legal_model] def probation : LegalModel (Option ContractKind → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 19 "1"
        "劳动合同期限三个月以上不满一年的，试用期不得超过一个月；劳动合同期限一年以上不满三年的，试用期不得超过二个月；三年以上固定期限和无固定期限的劳动合同，试用期不得超过六个月。"
     methods := [.literal, .systematic]
     conclusion := "复用既有上限。拟定的正试用期须在限内，且同一双方此前未约定过试用期。"
     scopeNote := "限另有独立合同期限的正试用期提案。正期限不足一月时已满月数为零。仅约定试用期的效力另核。非全日制超出本题范围。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 19 "2"
        "同一用人单位与同一劳动者只能约定一次试用期。", .relatedProvision, "重复约定独立受限。"⟩,
       ⟨laborContractFamily.source .amended2012 19 "3"
        "以完成一定工作任务为期限的劳动合同或者劳动合同期限不满三个月的，不得约定试用期。", .relatedProvision, "任务合同及短期合同上限为零。"⟩]
     externalFacts := ["合同类型及已满自然月数、同一双方已有试用约定、拟试用自然月数（有余进一）。零试用输入待核。"] },
   fun kind prior proposal =>
     if kind = some .partTime then .undetermined else
     match proposal with
     | none | some 0 => .undetermined
     | some (Nat.succ n) =>
       prior.not.and (match kind with
         | none => .undetermined
         | some k => .ofBool (n + 1 ≤ maxProbationMonths k))⟩

theorem probation_bands (m n : Nat) (prior : FactStatus) :
    probation.expected (some (.fixedTerm m)) prior (some (n+1)) = .established ↔
      prior = .negated ∧ ((3 ≤ m ∧ m < 12 ∧ n < 1) ∨
        (12 ≤ m ∧ m < 36 ∧ n < 2) ∨ (36 ≤ m ∧ n < 6)) := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [probation, FactStatus.and_eq_established_iff, neg]
  simp [maxProbationMonths, FactStatus.ofBool] <;> grind

theorem probation_limits (n : Nat) (k : Option ContractKind) (p : FactStatus) :
    probation.expected k p none = .undetermined ∧
    probation.expected k p (some 0) = .undetermined ∧
    probation.expected none .negated (some (n+1)) = .undetermined ∧
    probation.expected (some .partTime) p (some (n+1)) = .undetermined ∧
    (k ≠ some .partTime → probation.expected k .established (some (n+1)) = .negated) ∧
    probation.expected (some .projectBased) p (some (n+1)) = .negated ∧
    (probation.expected (some .openEnded) .negated (some (n+1)) = .established ↔ n < 6) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [probation]
  · simp [probation]
  · intro hk
    simp only [probation, ite_eq_right hk]
    rfl
  · cases p <;> rfl
  · change FactStatus.established.and (.ofBool (decide (n+1 ≤ 6))) = _ ↔ _
    rw [FactStatus.established_and]
    simp [FactStatus.ofBool] <;> grind

@[legal_model] def dismissal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 21 "1"
        "在试用期中，除劳动者有本法第三十九条和第四十条第一项、第二项规定的情形外，用人单位不得解除劳动合同。用人单位在试用期解除劳动合同的，应当向劳动者说明理由。"
     methods := [.literal, .systematic]
     conclusion := "在已核定的试用期中，分别判断本条解除禁令及实际解除而未向劳动者说明理由的情形。例外不消灭说明义务。"
     scopeNote := "仅查用人单位一方。未触发本条禁令不代表解除合法。"
     supporting := [
       ⟨clearGrounds.reading.source, .relatedProvision, "与第14条第2款第3项排除的事由相同。"⟩]
     externalFacts := ["第39条、第40条前两项事由及用人单位是否在试用期实际解除、是否已向劳动者说明理由。"] },
   fun a b c dismissed explained => (clearGrounds.expected a b c, dismissed.and explained.not)⟩

/-- 即使出现例外，实际解除仍须说明理由。 -/
theorem dismissal_limits (a b c d e : FactStatus) :
    ((dismissal.expected a b c d e).2 = .established ↔
      d = .established ∧ e = .negated) ∧
    ((dismissal.expected a b c d e).1 = .established ↔
      (a = .negated ∧ b = .negated) ∧ c = .negated) := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [dismissal, clearGrounds, neg, FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, true_and]

/-! ## 离职后的竞业限制 -/

/-- 第24条第1款的人选类别，第三类限其他负有保密义务者。 -/
@[legal_model, legal_non_action] inductive Personnel where
  | seniorManager | seniorTechnician | otherConfidential
  deriving DecidableEq, Repr

@[legal_model] def personnel : LegalModel (List Personnel) :=
  ⟨{ source := laborContractFamily.source .amended2012 24 "1"
        "竞业限制的人员限于用人单位的高级管理人员、高级技术人员和其他负有保密义务的人员。"
     methods := [.literal]
     conclusion := "三类列明人员构成身份范围。"
     scopeNote := "身份本身不证明接触秘密或条款生效。"
     externalFacts := ["人员的职务和保密义务须另核。"] },
   [.seniorManager, .seniorTechnician, .otherConfidential]⟩

@[legal_model] def personnelWords : LegalModel.EnumerationMapping personnel :=
  { entries := [("高级管理人员", [.seniorManager]), ("高级技术人员", [.seniorTechnician]),
      ("其他负有保密义务的人员", [.otherConfidential])] }

@[legal_model] def restriction :
    LegalModel ((Personnel → FactStatus) → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 24 "2"
        "在解除或者终止劳动合同后，前款规定的人员到与本单位生产或者经营同类产品、从事同类业务的有竞争关系的其他用人单位，或者自己开业生产或者经营同类产品、从事同类业务的竞业限制期限，不得超过二年。"
     methods := [.literal, .systematic]
     conclusion := "分列身份范围及离职竞业期限检查。到竞争单位或自己开业任一路径符合本款描述，才对范围内人员查二年上限。"
     scopeNote := "不判在职限制、接密事实、合理比例或效力。无相应人员或活动依据时期限适用待核。"
     supporting := [
       ⟨personnel.reading.source, .relatedProvision, "前款人员范围。"⟩]
     externalFacts := ["逐类身份、两种活动是否分别符合本款全部要件、离职限制自然月数（有余进一）。"] },
   fun member rival own months =>
     let covered := personnel.expected.foldr (fun k rest => (member k).or rest) .negated
     (covered, if covered.and (rival.or own) = .established then
        checkNat months (· ≤ 24) else .undetermined)⟩

theorem restriction_scope (f : Personnel → FactStatus) (r o : FactStatus) (m : Option Nat) :
    (restriction.expected f r o m).1 = .established ↔
      f .seniorManager = .established ∨ f .seniorTechnician = .established ∨
      f .otherConfidential = .established := by
  simp [restriction, personnel, orYes]

theorem restriction_limit (f : Personnel → FactStatus) (r o : FactStatus) (m : Option Nat) :
    let eligible := (restriction.expected f r o m).1 = .established ∧
      (r = .established ∨ o = .established)
    ((restriction.expected f r o m).2 = .established ↔ eligible ∧ ∃ n ≤ 24, m = some n) ∧
    ((restriction.expected f r o m).2 = .undetermined ↔ ¬eligible ∨ m = none) := by
  simp only [restriction, FactStatus.and_eq_established_iff, orYes]
  split <;> cases m <;> simp [checkNat, FactStatus.ofBool] <;> grind

/-- 离职竞业条款所在的文书。 -/
@[legal_model, legal_non_action] inductive Instrument where
  | employment | confidentiality
  deriving Repr, DecidableEq

@[legal_model] def instruments : LegalModel (List Instrument) :=
  ⟨{ source := laborContractFamily.source .amended2012 23 "2"
        "用人单位可以在劳动合同或者保密协议中与劳动者约定竞业限制条款"
     methods := [.literal]
     conclusion := "两种文书择一即可，不要求同时约定。"
     scopeNote := "只核文书种类，保密义务另查。" },
   [.employment, .confidentiality]⟩

@[legal_model] def instrumentWords : LegalModel.EnumerationMapping instruments :=
  { entries := [("劳动合同", [.employment]), ("保密协议", [.confidentiality])] }

@[legal_model] def monthly : LegalModel (FactStatus → (Instrument → FactStatus) →
    FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 23 "2"
        "对负有保密义务的劳动者，用人单位可以在劳动合同或者保密协议中与劳动者约定竞业限制条款，并约定在解除或者终止劳动合同后，在竞业限制期限内按月给予劳动者经济补偿。"
     methods := [.literal]
     conclusion := "核查负有保密义务者是否在劳动合同或保密协议中约定竞业限制并约定离职后限制期内按月补偿。"
     scopeNote := "只查约定内容。未约定补偿不直接推出条款无效或没有补偿请求权。"
     externalFacts := ["负保密义务、两种文件分别有竞业约定、补偿覆盖离职后限制期、按月给付约定。"] },
   fun duty clause post monthlyPay =>
     let agreed := instruments.expected.foldr (fun k rest => (clause k).or rest) .negated
     ((duty.and agreed).and post).and monthlyPay⟩

theorem monthly_terms (d p m : FactStatus) (f : Instrument → FactStatus) :
    monthly.expected d f p m = .established ↔
      ((d = .established ∧ (f .employment = .established ∨ f .confidentiality = .established)) ∧
        p = .established) ∧ m = .established := by
  simp [monthly, instruments, FactStatus.and_eq_established_iff, orYes]

/-! ## 经济性裁员。人数、事由、程序及人选分别核定。 -/
@[legal_model] def scale : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 41 "1"
        "有下列情形之一，需要裁减人员二十人以上或者裁减不足二十人但占企业职工总数百分之十以上的"
     methods := [.literal]
     conclusion := "二十人以上独立达到门槛，不足二十人时将人数乘十与企业职工总数比较。两条路径都含本数。"
     scopeNote := "输入顺序为拟裁人数、总人数。无职工、人数倒置或缺证待核。"
     externalFacts := ["同一方案与同一统计范围的两项人数。"] },
   fun counts =>
     match counts with
     | none => .undetermined
     | some (cuts, total) =>
       if total = 0 ∨ total < cuts then .undetermined
       else .ofBool (decide (20 ≤ cuts ∨ total ≤ 10 * cuts))⟩

theorem scale_exact (n total : Nat) :
    (scale.expected (some (n, total)) = .undetermined ↔ total = 0 ∨ total < n) ∧
    (scale.expected (some (n, total)) = .established ↔
      0 < total ∧ n ≤ total ∧ (20 ≤ n ∨ (n < 20 ∧ 100*n ≥ 10*total))) := by
  simp [scale, FactStatus.ofBool] <;> grind

theorem scale_transition (n : Nat) (lo : 0 < n) (hi : n < 20) :
    scale.expected (some (n, 10*n-1)) = .established ∧
    scale.expected (some (n, 10*n)) = .established ∧
    scale.expected (some (n, 10*n+1)) = .negated ∧
    scale.expected (some (20, 201+n)) = .established := by
  simp [scale, FactStatus.ofBool] <;> grind

/-- 第3项的三类调整。 -/
@[legal_model, legal_non_action] inductive Adjustment where
  | production | technology | operations
  deriving Repr, DecidableEq

@[legal_model] def adjustments : LegalModel (List Adjustment) :=
  ⟨{ source := laborContractFamily.source .amended2012 41 "1.3"
        "（三）企业转产、重大技术革新或者经营方式调整"
     methods := [.literal]
     conclusion := "三类调整择一。"
     scopeNote := "仍须另查合同变更后是否仍有裁员需要。"
     externalFacts := ["调整类别。"] },
   [.production, .technology, .operations]⟩

@[legal_model] def adjustmentWords : LegalModel.EnumerationMapping adjustments :=
  { entries := [("企业转产", [.production]), ("重大技术革新", [.technology]),
      ("经营方式调整", [.operations])] }

@[legal_model] def grounds :
    LegalModel (FactStatus → FactStatus → (Adjustment → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 41 "1.3"
        "（三）企业转产、重大技术革新或者经营方式调整，经变更劳动合同后，仍需裁减人员的；"
     methods := [.literal, .systematic]
     conclusion := "四项事由择一。第三项须经合同变更仍需裁减，第四项须重大变化导致不能履行。"
     scopeNote := "只检查经济性事由，不把经营方式调整本身视为可以裁员。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 41 "1"
        "有下列情形之一", .relatedProvision, "选择关系。"⟩,
       ⟨laborContractFamily.source .amended2012 41 "1.1"
        "（一）依照企业破产法规定进行重整的；", .relatedProvision, "重整。"⟩,
       ⟨laborContractFamily.source .amended2012 41 "1.2"
        "（二）生产经营发生严重困难的；", .relatedProvision, "严重困难。"⟩,
       ⟨adjustments.reading.source, .relatedProvision, "调整类型。"⟩,
       ⟨laborContractFamily.source .amended2012 41 "1.4"
        "（四）其他因劳动合同订立时所依据的客观经济情况发生重大变化，致使劳动合同无法履行的。", .relatedProvision, "重大变化与不能履行。"⟩]
     externalFacts := ["依法重整、生产经营严重困难、各类调整、经变更合同仍须裁减、订约依据的其他客观经济情况重大变化、由此无法履行。"] },
   fun reorg hardship adj stillNeeded change impossible =>
     let adjusted := adjustments.expected.foldr (fun k rest => (adj k).or rest) .negated
     ((reorg.or hardship).or (adjusted.and stillNeeded)).or (change.and impossible)⟩

theorem grounds_iff (r h : FactStatus) (a : Adjustment → FactStatus) (s c i : FactStatus) :
    grounds.expected r h a s c i = .established ↔
      ((r = .established ∨ h = .established) ∨
        ((a .production = .established ∨ a .technology = .established ∨
          a .operations = .established) ∧ s = .established)) ∨
        (c = .established ∧ i = .established) := by
  simp [grounds, adjustments, orYes, FactStatus.and_eq_established_iff]

@[legal_model] def procedure :
    LegalModel (Option (Nat × Nat) → FactStatus → Option Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 41 "1"
        "有下列情形之一，需要裁减人员二十人以上或者裁减不足二十人但占企业职工总数百分之十以上的，用人单位提前三十日向工会或者全体职工说明情况，听取工会或者职工的意见后，裁减人员方案经向劳动行政部门报告，可以裁减人员"
     methods := [.literal, .systematic]
     conclusion := "达到规模且具备事由，提前至少三十日说明，听取意见后向劳动行政部门报告方案，才通过本款检查。"
     scopeNote := "只核第1款。报告不等于审批。人数矛盾或未查明时不输出整体结论。第42条等个人保护另核。"
     supporting := [
       ⟨scale.reading.source, .relatedProvision, "裁员规模。"⟩,
       ⟨grounds.reading.source, .relatedProvision, "法定事由取前述四项的判断结果。"⟩]
     externalFacts := ["人数对、事由判断、说明距裁减日数、向工会或向全体职工说明、说明后听取工会或职工意见、随后且裁员前报告方案。"] },
   fun counts cause days union allStaff heard reported =>
     let size := scale.expected counts
     if size = .undetermined then .undetermined
     else ((((size.and cause).and (checkNat days (30 ≤ ·))).and
       (union.or allStaff)).and heard).and reported⟩

theorem procedure_iff (counts : Option (Nat × Nat)) (cause : FactStatus)
    (days : Option Nat) (u a h r : FactStatus) :
    procedure.expected counts cause days u a h r = .established ↔
      ((((scale.expected counts = .established ∧ cause = .established) ∧
        (∃ d, days = some d ∧ 30 ≤ d)) ∧ (u = .established ∨ a = .established)) ∧
        h = .established) ∧ r = .established := by
  have day : checkNat days (30 ≤ ·) = .established ↔ ∃ d, days = some d ∧ 30 ≤ d := by
    cases days <;> simp [checkNat, FactStatus.ofBool] <;> grind
  simp only [procedure]
  split
  · grind
  simp only [FactStatus.and_eq_established_iff, orYes, day]

theorem missing_evidence (cause u a h r : FactStatus) (d : Option Nat) (n : Nat) :
    procedure.expected none cause d u a h r = .undetermined ∧
    procedure.expected (some (20, 20+n)) .established none .established a
      .established .established = .undetermined := by
  have size : scale.expected (some (20, 20+n)) = .established := by
    rw [(scale_exact _ _).2]
    omega
  refine ⟨rfl, ?_⟩
  simp only [procedure, size]
  rfl

example : procedure.expected (some (19, 190)) .established (some 30)
    .negated .established .established .established = .established := by decide
example : procedure.expected (some (19, 191)) .established (some 30)
    .negated .established .established .established = .negated := by decide

/-- 与家庭就业情况合并核查的扶养对象。 -/
@[legal_model, legal_non_action] inductive Dependent where
  | elder | minor
  deriving DecidableEq, Repr

@[legal_model] def dependents : LegalModel (List Dependent) :=
  ⟨{ source := laborContractFamily.source .amended2012 41 "2.3"
        "有需要扶养的老人或者未成年人"
     methods := [.literal]
     conclusion := "老人、未成年人有一类需要扶养即可。"
     scopeNote := "本项还要求家庭无其他就业人员。" },
   [.elder, .minor]⟩

@[legal_model] def dependentWords : LegalModel.EnumerationMapping dependents :=
  { entries := [("老人", [.elder]), ("未成年人", [.minor])] }

@[legal_model] def priority : LegalModel (FactStatus → FactStatus → FactStatus →
    (Dependent → FactStatus) → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 41 "2"
        "裁减人员时，应当优先留用下列人员"
     methods := [.literal, .systematic]
     conclusion := "较长期固定期限、无固定期限及家庭负担三类择一。家庭分支要求无其他就业人员并有需扶养老人或未成年人。"
     scopeNote := "限本条裁员中同一劳动者的同一现行合同。合同类别冲突待核，不排列类别间的先后。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 41 "2.1"
        "（一）与本单位订立较长期限的固定期限劳动合同的；", .relatedProvision, "较长期限。"⟩,
       ⟨laborContractFamily.source .amended2012 41 "2.2"
        "（二）与本单位订立无固定期限劳动合同的；", .relatedProvision, "无固定期限。"⟩,
       ⟨laborContractFamily.source .amended2012 41 "2.3"
        "（三）家庭无其他就业人员，有需要扶养的老人或者未成年人的。", .relatedProvision, "家庭负担。"⟩]
     externalFacts := ["较长期固定期限、无固定期限、家庭无其他就业人员、有需扶养老人、有需扶养未成年人。"] },
   fun longFixed indefinite sole needs =>
     if longFixed = .established ∧ indefinite = .established then .undetermined
     else
       let support := dependents.expected.foldr (fun k rest => (needs k).or rest) .negated
       (longFixed.or indefinite).or (sole.and support)⟩

theorem priority_iff (l i s : FactStatus) (needs : Dependent → FactStatus) :
    priority.expected l i s needs = .established ↔
      ¬(l = .established ∧ i = .established) ∧
      ((l = .established ∨ i = .established) ∨
        s = .established ∧ (needs .elder = .established ∨ needs .minor = .established)) := by
  simp only [priority]
  split
  · grind
  simp [dependents, orYes, FactStatus.and_eq_established_iff]
  grind

theorem priority_conflict (s : FactStatus) (needs : Dependent → FactStatus) :
    priority.expected .established .established s needs = .undetermined ∧
    priority.expected .negated .negated .negated needs = .negated := by
  exact ⟨rfl, rfl⟩

/- 条项定位回归。主引与跨款支持分别核查，防止修改条号后算术证明仍然通过。 -/
example :
    [written.reading, tenYears.reading, reform.reading, clearGrounds.reading,
      openTerm.reading, probation.reading, dismissal.reading, instruments.reading,
      monthly.reading, personnel.reading, restriction.reading, scale.reading,
      adjustments.reading, grounds.reading, procedure.reading, dependents.reading,
      priority.reading].map (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(10,"2"), (14,"2.1"), (14,"2.2"), (14,"2.3"), (14,"2"), (19,"1"),
      (21,"1"), (23,"2"), (23,"2"), (24,"1"), (24,"2"), (41,"1"), (41,"1.3"),
      (41,"1.3"), (41,"1"), (41,"2.3"), (41,"2")] := by decide

example :
    (probation.reading.supporting ++ grounds.reading.supporting ++ priority.reading.supporting).map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(19,"2"), (19,"3"), (41,"1"), (41,"1.1"), (41,"1.2"), (41,"1.3"),
      (41,"1.4"), (41,"2.1"), (41,"2.2"), (41,"2.3")] := by decide

end CnLaw.Semantics.Social.LaborContractFormation.Terms

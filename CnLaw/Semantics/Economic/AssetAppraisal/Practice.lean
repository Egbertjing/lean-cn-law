import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国资产评估法》执业、签署与合同权利
2016-07-02 通过，2016-12-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a57124de6414b9eb2db48bfcdaef0c3.html

第8条区分专业人员，第5、14条核对同一时点的执业机构。
第14、20条分别查同一报告的个人签署和机构出具。第18、19、30条区分双方权利。
各项只核所引条文。未核实主体时不判其行为合法、违法或免责。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisal.Practice
open CnLaw CnLaw.Organization

/-- 第8条第1款的人员类别。 -/
@[legal_model, legal_non_action] inductive Professional where
  | appraiser  -- 评估师
  | other      -- 其他具备专业知识及实践经验的评估从业人员
  deriving DecidableEq, Repr

@[legal_model] def professions : LegalModel (List Professional) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 8, "1"⟩,
        "评估专业人员包括评估师和其他具有评估专业知识及实践经验的评估从业人员。"⟩
     methods := [.literal]
     conclusion := "评估师与其他符合条件的从业人员均属评估专业人员。"
     scopeNote := "仅列本款两类，不列评估师专业类别。" },
   [.appraiser, .other]⟩

@[legal_model] def professionTerms : LegalModel.EnumerationMapping professions where
  entries := [("评估师", [.appraiser]), ("其他具有评估专业知识及实践经验的评估从业人员", [.other])]

/-- 对已核为评估专业人员者分类。未通过考试而另一类要件不齐时，须复核身份。 -/
@[legal_model] def category :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Professional) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 8, "2"⟩,
        "评估师是指通过评估师资格考试的评估专业人员。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨professions.reading.source, .relatedProvision, "第一款规定其他从业人员的两个条件。"⟩]
     conclusion := "在专业人员中按考试区分，其他一类还须核对知识及经验。"
     scopeNote := "不从考试单独推定专业人员身份。资料不全或矛盾时不分配类别。"
     externalFacts := ["专业人员身份、是否通过资格考试、专业知识、实践经验。"] },
   fun professional exam knowledge experience =>
     if professional = .established then
       if exam = .established then some .appraiser
       else if exam = .negated ∧ knowledge.and experience = .established then some .other
       else none
     else none⟩

theorem appraiser_iff (p e k x : FactStatus) :
    category.expected p e k x = some .appraiser ↔ p = .established ∧ e = .established := by
  simp only [category]
  split <;> simp_all

theorem other_iff (p e k x : FactStatus) :
    category.expected p e k x = some .other ↔
      p = .established ∧ e = .negated ∧ k = .established ∧ x = .established := by
  cases e <;> simp [category, FactStatus.and_eq_established_iff]

theorem unresolved_iff (p e k x : FactStatus) :
    category.expected p e k x = none ↔
      p ≠ .established ∨ e = .undetermined ∨
        (e = .negated ∧ (k ≠ .established ∨ x ≠ .established)) := by
  cases p <;> cases e <;> cases k <;> cases x <;> decide

/-- 已在从事业务。加入事实与同时执业的不同机构数分别取证。 -/
@[legal_model] def affiliation : LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 5, "1"⟩,
        "评估专业人员从事评估业务，应当加入评估机构，并且只能在一个评估机构从事业务。"⟩
     methods := [.literal]
     conclusion := "加入义务与单一机构执业须同时满足。"
     scopeNote := "限正在执业的评估专业人员。零家表示未在机构执业，机构数未知仍可核实未加入。"
     externalFacts := ["执业主体身份、已加入评估机构、同一时点执业机构数。"] },
   fun subject joined count =>
     if subject = .established then
       joined.and (match count with
         | none => .undetermined
         | some n => FactStatus.ofBool (n == 1))
     else .undetermined⟩

theorem affiliation_iff (p j : FactStatus) (n : Option Nat) :
    affiliation.expected p j n = .established ↔
      p = .established ∧ j = .established ∧ n = some 1 := by
  cases p <;> cases n <;> simp [affiliation, FactStatus.and_eq_established_iff, FactStatus.ofBool]
  split <;> simp_all

@[legal_model] def concurrent : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 14, "1.2"⟩,
        "同时在两个以上评估机构从事业务；"⟩
     methods := [.literal]
     conclusion := "两个以上包含两家。"
     scopeNote := "只判断本项禁止行为，不累计先后任职。"
     externalFacts := ["评估专业人员身份、同时执业的不同机构数。"] },
   fun subject count =>
     if subject = .established then
       match count with
       | none => .undetermined
       | some n => if 2 ≤ n then .established else .negated
     else .undetermined⟩

theorem concurrent_iff (p : FactStatus) (n : Nat) :
    concurrent.expected p (some n) = .established ↔ p = .established ∧ 1 < n := by
  cases p <;> simp [concurrent]
  omega

theorem missing_count (p j : FactStatus) :
    concurrent.expected p none = .undetermined ∧
    (affiliation.expected p j none = .negated ↔ p = .established ∧ j = .negated) := by
  cases p <;> cases j <;> decide

theorem practice_boundary (j : FactStatus) :
    affiliation.expected .established j (some 0) = .negated ∧
    concurrent.expected .established (some 0) = .negated ∧
    affiliation.expected .established j (some 1) = j ∧
    concurrent.expected .established (some 1) = .negated ∧
    affiliation.expected .established j (some 2) = .negated ∧
    concurrent.expected .established (some 2) = .established ∧
    concurrent.expected .established (some 3) = .established := by
  cases j <;> decide

/-- 签名属实仍须查本人是否承办。 -/
@[legal_model] def unhandled : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 14, "1.5"⟩,
        "签署本人未承办业务的评估报告；"⟩
     methods := [.literal]
     conclusion := "签署与本人未承办并存才命中本项。"
     scopeNote := "不由机构指定推定实际承办。"
     externalFacts := ["专业人员身份、本人签署、本人承办。"] },
   fun p signed handled => if p = .established then signed.and handled.not else .undetermined⟩

theorem unhandled_iff (p s h : FactStatus) :
    unhandled.expected p s h = .established ↔
      p = .established ∧ s = .established ∧ h = .negated := by
  cases p <;> cases s <;> cases h <;> decide

/-- 同一份报告的两项内容事实。重大性由外部核实。 -/
@[legal_model] structure Report where
  falseReport : FactStatus
  materialOmission : FactStatus

@[legal_model] def improperSignature : LegalModel (FactStatus → FactStatus → Report → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 14, "1.7"⟩,
        "签署虚假评估报告或者有重大遗漏的评估报告；"⟩
     methods := [.literal]
     conclusion := "任一内容问题与签署并存即命中本项。"
     scopeNote := "承办者也受本项约束。"
     externalFacts := ["专业人员身份、本人签署、报告虚假或有重大遗漏的各自事实。"] },
   fun p signed r =>
     if p = .established then signed.and (r.falseReport.or r.materialOmission) else .undetermined⟩

@[legal_model] def improperIssue : LegalModel (FactStatus → FactStatus → Report → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 20, "1.6"⟩,
        "出具虚假评估报告或者有重大遗漏的评估报告；"⟩
     methods := [.literal]
     conclusion := "评估机构实际出具报告且有任一所列问题即命中本项。"
     scopeNote := "单独核对机构行为，不从个人签名推定机构已经出具。"
     externalFacts := ["评估机构身份、该机构出具、报告虚假或有重大遗漏的各自事实。"] },
   fun agency issued r =>
     if agency = .established then issued.and (r.falseReport.or r.materialOmission) else .undetermined⟩

theorem issue_iff (a i : FactStatus) (r : Report) :
    improperIssue.expected a i r = .established ↔
      a = .established ∧ i = .established ∧
        (r.falseReport = .established ∨ r.materialOmission = .established) := by
  obtain ⟨f, m⟩ := r
  cases a <;> cases i <;> cases f <;> cases m <;> decide

theorem signature_iff (p s : FactStatus) (r : Report) :
    improperSignature.expected p s r = .established ↔
      p = .established ∧ s = .established ∧
        (r.falseReport = .established ∨ r.materialOmission = .established) := by
  obtain ⟨f, m⟩ := r
  cases p <;> cases s <;> cases f <;> cases m <;> decide

/-- 实际承办者已签署有重大遗漏的报告，机构尚未出具。 -/
theorem signed_before_issue (f : FactStatus) :
    unhandled.expected .established .established .established = .negated ∧
    improperSignature.expected .established .established ⟨f, .established⟩ = .established ∧
    improperIssue.expected .established .negated ⟨f, .established⟩ = .negated := by
  cases f <;> decide

/-- 以下两条的首个输入核实同一委托合同中双方的主体关系。 -/
@[legal_model] def refusal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 18, "1"⟩,
        "委托人拒绝提供或者不如实提供执行评估业务所需的权属证明、财务会计信息和其他资料的，评估机构有权依法拒绝其履行合同的要求。"⟩
     methods := [.literal]
     conclusion := "查所涉资料是否业务所需，再查拒绝提供或不如实提供。"
     scopeNote := "核对拒绝履行要求的权利依据，不判合同解除。两种行为可涉及同批不同资料。"
     externalFacts := ["评估机构与委托人的合同关系、所查资料的必要性、委托人拒绝提供、不如实提供。"] },
   fun parties necessary withheld untruthful =>
     if parties = .established then necessary.and (withheld.or untruthful) else .undetermined⟩

theorem refusal_iff (n w u : FactStatus) :
    refusal.expected .established n w u = .established ↔
      n = .established ∧ (w = .established ∨ u = .established) := by
  cases n <;> cases w <;> cases u <;> decide

@[legal_model] def termination : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 19, "1"⟩,
        "委托人要求出具虚假评估报告或者有其他非法干预评估结果情形的，评估机构有权解除合同。"⟩
     methods := [.literal]
     conclusion := "要求出具虚假报告与其他非法干预各自足以产生本条解除权。"
     scopeNote := "不要求已出具，不判断解除权是否已经行使。"
     externalFacts := ["评估机构与委托人的合同关系、委托人的虚假报告要求、其他非法干预评估结果的事实。"] },
   fun parties demand interference =>
     if parties = .established then demand.or interference else .undetermined⟩

theorem termination_iff (d i : FactStatus) :
    termination.expected .established d i = .established ↔ d = .established ∨ i = .established := by
  cases d <;> cases i <;> decide

theorem parties_unverified (p n w u d i : FactStatus) (h : p ≠ .established) :
    refusal.expected p n w u = .undetermined ∧
    termination.expected p d i = .undetermined := by
  simp [refusal, termination, h]

theorem withheld_only (u : FactStatus) :
    refusal.expected .established .established .established u = .established ∧
    termination.expected .established .negated .negated = .negated ∧
    termination.expected .established .negated .undetermined = .undetermined := by
  cases u <;> decide

/-- 请求内容另查。第30条未回答的其他请求保留未决。 -/
@[legal_model] def explanation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 30, "1"⟩,
        "委托人对评估报告有异议的，可以要求评估机构解释。"⟩
     methods := [.literal]
     conclusion := "委托人对报告有异议时可向评估机构要求解释。"
     scopeNote := "按单项请求核验。其他主体或其他请求（如重新评估）在此未决。"
     externalFacts := ["请求人是否委托人、是否对报告有异议、请求内容是否为要求评估机构解释。"] },
   fun client objection asksExplanation =>
     if client = .established ∧ asksExplanation = .established then objection else .undetermined⟩

theorem explanation_iff (c o e : FactStatus) :
    explanation.expected c o e = .established ↔
      c = .established ∧ o = .established ∧ e = .established := by
  cases c <;> cases o <;> cases e <;> decide

theorem other_request (c o : FactStatus) :
    explanation.expected c o .negated = .undetermined ∧
    explanation.expected c o .undetermined = .undetermined := by
  cases c <;> cases o <;> decide

example (i : FactStatus) :
    refusal.expected .established .established .negated .negated = .negated ∧
    termination.expected .established .established i = .established := by
  cases i <;> decide

example : explanation.expected .established .established .established = .established ∧
    termination.expected .established .negated .negated = .negated := by decide

-- 同一条的不同款项及相邻条文易错位，按上述规则的顺序复核条、款、项。
example :
    [professions.reading.source, category.reading.source, affiliation.reading.source,
     concurrent.reading.source, unhandled.reading.source, improperSignature.reading.source,
     improperIssue.reading.source, refusal.reading.source, termination.reading.source,
     explanation.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(8, "1"), (8, "2"), (5, "1"), (14, "1.2"), (14, "1.5"), (14, "1.7"),
     (20, "1.6"), (18, "1"), (19, "1"), (30, "1")] := by decide

end CnLaw.Semantics.Economic.AssetAppraisal.Practice

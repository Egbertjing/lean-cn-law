import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 个人信息保护负责人、定期合规审计与未成年人专项审计

同一个人信息处理者。以《个人信息保护法》第52条第一款、第54条为基础，
分列《个人信息保护合规审计管理办法》第12条第一款、第4条及《未成年人网络保护条例》
第37条的要求。第4条的两种计数读法仅作比较。政策问答不作为规章或有权解释登记。
对照场景为2026年4月29日问答发布后。版本、适用范围及外部证据见双语映射。
-/

namespace CnLaw.Semantics.PersonalInformation.PeriodicAudit
open CnLaw CnLaw.Organization CnLaw.Interpretation

/-- processor 为本专题共同的个人信息处理者身份。domesticAudit 为审计在境内开展，
excluded 为办法第19条排除的主体。people 是当前仍处理的自然人数，已去重、剔除
仅有已删除信息的人。minorProcessing 指核查年度内第37条范围内的未成年人信息处理，
与当前存量时点不同。三值事实中，未核定不等于否定。 -/
@[legal_model] structure Facts where
  processor : FactStatus
  domesticAudit : FactStatus
  excluded : FactStatus
  people : Option Nat
  minorProcessing : FactStatus
  deriving DecidableEq, Repr

/-- 只输出各依据下的触发事实。后四项分别为办法中的负责人要求、两种两年频次读法、
未成年人每年审计并及时报告。某项否定不推断其他规范无要求。 -/
@[legal_model] structure Duties where
  periodic : FactStatus
  officer : FactStatus
  twoYearsStrict : FactStatus
  twoYearsGuidance : FactStatus
  minorAnnual : FactStatus
  deriving DecidableEq, Repr

/-- 第2、19条只限定部门规章适用范围，不能用来排除上位法。 -/
@[legal_model] def scope : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cac-order-18" "个人信息保护合规审计管理办法",
                  "2025-05-01", 2, "1"⟩, "在中华人民共和国境内开展个人信息保护合规审计，适用本办法。"⟩
     supporting := [⟨⟨⟨.pending "cac-order-18" "个人信息保护合规审计管理办法", "2025-05-01", 19, "1"⟩,
                      "对国家机关和法律、法规授权的具有管理公共事务职能的组织的个人信息保护合规审计，不适用本办法。"⟩,
                      .relatedProvision, "主体排除只作用于本办法。"⟩]
     methods := [.literal, .systematic]
     conclusion := "境内审计须结合主体排除条款。"
     scopeNote := "仅限办法对该处理者的审计要求。"
     externalFacts := ["处理者身份、审计地域、主体性质及授权依据。"] },
   fun f => f.processor.and (f.domesticAudit.and f.excluded.not)⟩

/-- 第52条的数量留给网信部门规定。这里仅核对第12条第一款的指定要求。 -/
@[legal_model] def designation : LegalModel (Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_064", "2021-11-01"⟩ 52 "1"
       "处理个人信息达到国家网信部门规定数量的个人信息处理者应当指定个人信息保护负责人，负责对个人信息处理活动以及采取的保护措施等进行监督。"
     supporting := [⟨scope.reading.source.atPosition 12 "1"
       "处理100万人以上个人信息的个人信息处理者应当指定个人信息保护负责人，负责个人信息处理者的个人信息保护合规审计工作。",
       .companionNorm, "第12条第一款规定的指定门槛及审计职责，限办法适用范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "100万人以上包含100万人。"
     scopeNote := "只判该数量路径，不判断其他依据、履职、联系方式公开或报送。"
     externalFacts := ["办法适用事实及当前处理人数。"] },
   fun f => (scope.expected f).and (match f.people with
     | none => .undetermined
     | some n => .ofBool (decide (1000000 ≤ n)))⟩

/-- 两列依次采用严格大于、含本数。仅共用计数事实，不选择口径。 -/
@[legal_model] def biennial : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := scope.reading.source.atPosition 4 "1"
       "处理超过1000万人个人信息的个人信息处理者，应当每两年至少开展一次个人信息保护合规审计。"
     methods := [.literal, .systematic]
     conclusion := "一般文义与网信办2026年4月问答的计数口径并列。"
     scopeNote := "限第4条两年至少一次的触发条件。问答不代替规章，未决定读法优先性。"
     assumptions := ["两列均用同一时点已去重的存量自然人数。问答第一问说明计数含本数，第二问另列参考频次。"]
     externalFacts := ["办法适用事实、当前处理人数，缺证传入 none。"] },
   fun f =>
     let s := scope.expected f
     match f.people with
     | none => (s.and .undetermined, s.and .undetermined)
     | some n => (s.and (.ofBool (decide (10000000 < n))),
                  s.and (.ofBool (decide (10000000 ≤ n))))⟩

/-- 年度核查对象须包含未成年人信息处理。身份识别方式不是另加门槛。 -/
@[legal_model] def annual : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "state-council-order-766" "未成年人网络保护条例",
                  "2024-01-01", 37, "1"⟩,
       "个人信息处理者应当自行或者委托专业机构每年对其处理未成年人个人信息遵守法律、行政法规的情况进行合规审计，并将审计情况及时报告网信等部门。"⟩
     methods := [.literal]
     conclusion := "对该年度内的未成年人信息处理另核每年审计及及时报告，不以达到一般人数门槛为条件。"
     scopeNote := "仅第37条。未成年人依本条适用范围认定，不以未满14岁代替。"
     externalFacts := ["个人信息处理者身份及核查年度内本条适用的处理活动。"] },
   fun f => f.processor.and f.minorProcessing⟩

/-- 第54条的一般要求与具体审计频次、负责人及专项审计分别输出。 -/
@[legal_model] def duties : LegalModel (Facts → Duties) :=
  ⟨{ source := designation.reading.source.atPosition 54 "1"
       "个人信息处理者应当定期对其处理个人信息遵守法律、行政法规的情况进行合规审计。"
     supporting := [⟨designation.reading.source, .relatedProvision, "负责人指定另核。"⟩,
                    ⟨biennial.reading.source, .companionNorm, "适用范围内另核两年频次。"⟩,
                    ⟨annual.reading.source, .companionNorm, "未成年人专项每年审计和及时报告另核。"⟩]
     methods := [.literal, .systematic]
     conclusion := "一般条文没有设置人数下限。未触发两年频次，不推出一般定期审计要求消失。"
     scopeNote := "各项仅回答相应规范是否给出该要求；不评价具体到期日、简化或免予重复开展、监管责令和处罚。"
     externalFacts := ["各项法定身份、审计地点、现有信息人数及核查年度内涉及未成年人的事实。"] },
   fun f =>
     let both := biennial.expected f
     ⟨f.processor, designation.expected f, both.1, both.2, annual.expected f⟩⟩

/-- 已届核查期内的自行审计、委托专业机构审计、及时报告，均只指该年度专项。
未触发或触发未核实时不作履行结论；未做审计却称已报送该次审计情况时退回核实。 -/
@[legal_model] def minorPerformance : LegalModel
    (Facts → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ annual.reading with
     conclusion := "自行或委托专业机构任一路径完成，并及时报告该项审计情况，才肯定履行。"
     scopeNote := "只查已届期的第37条要求。证据相互矛盾时不认定。"
     externalFacts := ["专项范围、已届核查期、两种方式是否实际完成、是否及时向网信等部门报告。"] },
   fun f internal delegated reported =>
     let completed := internal.or delegated
     if annual.expected f ≠ .established then .undetermined
     else if completed = .negated ∧ reported = .established then .undetermined
     else completed.and reported⟩

/-- 共同比较范围仅含人数已核实、办法适用的事实。 -/
@[legal_model] def strictReading : Candidate Facts where
  id := "cac18-art4-strict"
  provisionId := "cac-order-18#art4p1"
  methods := [.literal]
  basis := { kind := .adminNormative, sourceTitle := "个人信息保护合规审计管理办法第4条"
             documentNumber := "国家互联网信息办公室令第18号", effectiveDate := some 20250501
             scopeNote := "按超过的通常文义，严格大于。" }
  status := .admissibleOpen
  applies := fun f => scope.expected f = .established ∧ f.people.isSome = true
  holds := fun f => (biennial.expected f).1 = .established

@[legal_model] def guidanceReading : Candidate Facts :=
  { strictReading with
    id := "cac18-art4-inclusive"
    methods := [.systematic]
    basis := { strictReading.basis with
      scopeNote := "以同一规章为依据，参考网信办2026年4月29日政策法规问答第一问的含本数口径。仅在问答公布后比较，不作溯及判断。"
      effectiveDate := some 20260429 }
    holds := fun f => (biennial.expected f).2 = .established }

@[legal_model] def readings : LegalModel (Candidate Facts × Candidate Facts) :=
  ⟨{ biennial.reading with
     scopeNote := "两个开放候选。比较时点不早于2026年4月29日，第二项日期仅表示可参考问答的起点。" },
   (strictReading, guidanceReading)⟩

/-- 办法适用的必要和充分前提，不能只由人数倒推出。 -/
theorem scope_iff (f : Facts) :
    scope.expected f = .established ↔ f.processor = .established ∧
    f.domesticAudit = .established ∧ f.excluded = .negated := by
  simp [scope, FactStatus.and_eq_established_iff]
  cases f.excluded <;> simp [FactStatus.not]

/-- 已知人数时，指定门槛包含100万本数。 -/
theorem officer_iff (f : Facts) (n : Nat) :
    (duties.expected {f with people := some n}).officer = .established ↔
    scope.expected f = .established ∧ 1000000 ≤ n := by
  change (scope.expected f).and (.ofBool (decide (1000000 ≤ n))) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  by_cases h : 1000000 ≤ n <;> simp [h, FactStatus.ofBool]

/-- 第4条的两个读法共享主体和地域前提，只有比较符不同。 -/
theorem strict_iff (f : Facts) (n : Nat) :
    (duties.expected {f with people := some n}).twoYearsStrict = .established ↔
    scope.expected f = .established ∧ 10000000 < n := by
  change (scope.expected f).and (.ofBool (decide (10000000 < n))) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  by_cases h : 10000000 < n <;> simp [h, FactStatus.ofBool]

theorem guidance_iff (f : Facts) (n : Nat) :
    (duties.expected {f with people := some n}).twoYearsGuidance = .established ↔
    scope.expected f = .established ∧ 10000000 ≤ n := by
  change (scope.expected f).and (.ofBool (decide (10000000 ≤ n))) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  by_cases h : 10000000 ≤ n <;> simp [h, FactStatus.ofBool]

/-- 在适用且计数明确时，两列发生差异当且仅当恰好为1000万人。 -/
theorem disagreement_iff (f : Facts) (n : Nat) (hs : scope.expected f = .established) :
    let d := duties.expected {f with people := some n}
    d.twoYearsStrict ≠ d.twoYearsGuidance ↔ n = 10000000 := by
  change (scope.expected f).and (.ofBool (decide (10000000 < n))) ≠
    (scope.expected f).and (.ofBool (decide (10000000 ≤ n))) ↔ _
  rw [hs, FactStatus.established_and, FactStatus.established_and]
  by_cases lt : 10000000 < n <;> by_cases le : 10000000 ≤ n <;>
    simp [lt, le, FactStatus.ofBool] <;> omega

/-- 共同适用域有见证。两种读法的资格和结论均直接来自登记的候选。 -/
theorem candidate_disagreement :
    DisagreeOn (fun f => readings.expected.1.eligibleAt 20260429 f ∧
                          readings.expected.2.eligibleAt 20260429 f)
      readings.expected.1.holds readings.expected.2.holds := by
  refine ⟨⟨.established, .established, .negated, some 10000000, .negated⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩, Or.inr ⟨rfl, ?_⟩⟩
  intro h
  cases h

/-- 任一读法的两年要求成立，指定门槛也已命中，反向推理在100万人处失败。 -/
theorem two_years_implies_officer (f : Facts) (n : Nat) :
    let d := duties.expected {f with people := some n}
    (d.twoYearsStrict = .established ∨ d.twoYearsGuidance = .established) →
    d.officer = .established := by
  dsimp only
  rw [strict_iff, guidance_iff, officer_iff]
  rintro (⟨h, hn⟩ | ⟨h, hn⟩) <;> exact ⟨h, by omega⟩

/-- 负责人门槛、争议点前后各一人与本数。 -/
theorem threshold_edges (f : Facts) (hs : scope.expected f = .established) :
    let d := fun n => duties.expected {f with people := some n}
    (d 999999).officer = .negated ∧ (d 1000000).officer = .established ∧
    (d 1000001).officer = .established ∧ (d 1000000).twoYearsGuidance = .negated ∧
    (d 9999999).twoYearsStrict = .negated ∧ (d 9999999).twoYearsGuidance = .negated ∧
    (d 10000000).twoYearsStrict = .negated ∧ (d 10000000).twoYearsGuidance = .established ∧
    (d 10000001).twoYearsStrict = .established ∧ (d 10000001).twoYearsGuidance = .established := by
  obtain ⟨hp, hd, he⟩ := (scope_iff f).mp hs
  simp [duties, designation, biennial, scope, hp, hd, he, FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-- 定期审计的基础义务不能由数量要求未触发而否定。 -/
theorem periodic_below_threshold (f : Facts) (n : Nat) (hp : f.processor = .established)
    (hn : n < 1000000) :
    let d := duties.expected {f with people := some n}
    d.periodic = .established ∧ d.officer = .negated ∧
    d.twoYearsStrict = .negated ∧ d.twoYearsGuidance = .negated := by
  have ha : ¬ 1000000 ≤ n := by omega
  have hb : ¬ 10000000 < n := by omega
  have hc : ¬ 10000000 ≤ n := by omega
  have absorb (s : FactStatus) : s.and .negated = .negated := by cases s <;> rfl
  simp [duties, designation, biennial, ha, hb, hc, hp, FactStatus.ofBool, absorb]

/-- 已核实的办法排除事实只关闭本办法的数量路径。未知人数也不改变此项结论。 -/
theorem excluded_keeps_other_bases (f : Facts) (he : f.excluded = .established) :
    duties.expected f =
      ⟨f.processor, .negated, .negated, .negated, f.processor.and f.minorProcessing⟩ := by
  have hs : scope.expected f = .negated := by
    cases hp : f.processor <;> cases hd : f.domesticAudit <;>
      simp [scope, he, hp, hd, FactStatus.not, FactStatus.and]
  cases h : f.people <;> simp [duties, designation, biennial, annual, hs, h, FactStatus.and]

/-- 适用办法但证据中没有人数，三项数量判断都待定。 -/
theorem count_unknown (f : Facts) (hs : scope.expected f = .established) :
    duties.expected {f with people := none} =
      ⟨.established, .undetermined, .undetermined, .undetermined, f.minorProcessing⟩ := by
  obtain ⟨hp, hd, he⟩ := (scope_iff f).mp hs
  simp [duties, designation, biennial, annual, scope, hp, hd, he, FactStatus.not, FactStatus.established_and]

/-- 未成年人专项取决于年度内的实际处理，与当前存量和办法排除范围独立。 -/
theorem annual_iff (f : Facts) :
    (duties.expected f).minorAnnual = .established ↔
    f.processor = .established ∧ f.minorProcessing = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 变更专项处理事实，仅改变年度专项判断，不改变其余各项。 -/
theorem annual_independent (f : Facts) (hp : f.processor = .established) (m : FactStatus) :
    duties.expected {f with minorProcessing := m} = {duties.expected f with minorAnnual := m} := by
  cases f with
  | mk p d e n a =>
    change p = .established at hp
    subst p
    cases m <;> rfl

/-- 对已经届期的核查，任一路径完成与及时报告缺一不可。 -/
theorem annual_performance_iff (f : Facts) (i d r : FactStatus) :
    minorPerformance.expected f i d r = .established ↔
    annual.expected f = .established ∧ (i = .established ∨ d = .established) ∧ r = .established := by
  by_cases h : annual.expected f = .established
  · cases i <;> cases d <;> cases r <;> simp [minorPerformance, h, FactStatus.or, FactStatus.and]
  · simp [minorPerformance, h]

theorem annual_not_confirmed (f : Facts) (i d r : FactStatus)
    (h : annual.expected f ≠ .established) :
    minorPerformance.expected f i d r = .undetermined := by
  simp [minorPerformance, h]

theorem conflicting_report (f : Facts) :
    minorPerformance.expected f .negated .negated .established = .undetermined := by
  simp [minorPerformance, FactStatus.or]

/-- 两依据的比较起点不同。固定可比事实后核对时间边界，保留问答发布前的区别。 -/
theorem reading_windows (f : Facts) (day : Nat)
    (hs : scope.expected f = .established) (hn : f.people.isSome = true) :
    (readings.expected.1.eligibleAt day f ↔ 20250501 ≤ day) ∧
    (readings.expected.2.eligibleAt day f ↔ 20260429 ≤ day) := by
  simp [readings, Candidate.eligibleAt, strictReading, guidanceReading, Candidate.isCurrent,
    CandidateStatus.inCurrentRuleSet, AuthorityBasis.activeOn, hs, hn]

/-- 在分歧点不能借共同结论接口擅自选定任一答案。 -/
theorem no_consensus_at_equality (f : Facts) (day : Nat) (answer : Prop)
    (hs : scope.expected f = .established) (hn : f.people = some 10000000)
    (hd : 20260429 ≤ day) :
    ¬ ConclusionAt [readings.expected.1, readings.expected.2] day f answer := by
  intro hc
  obtain ⟨hl, hr⟩ := reading_windows f day hs (by simp [hn])
  have left := hc.2 _ (List.Mem.head _) (hl.mpr (by omega))
  have right := hc.2 _ (List.mem_cons_of_mem _ (List.Mem.head _)) (hr.mpr hd)
  have yes : readings.expected.2.holds f := by
    change (biennial.expected f).2 = .established
    simp [biennial, hn, hs, FactStatus.ofBool, FactStatus.and]
  have no : ¬ readings.expected.1.holds f := by
    change (biennial.expected f).1 ≠ .established
    simp [biennial, hn, hs, FactStatus.ofBool, FactStatus.and]
  exact no (left.mpr (right.mp yes))

/-- 同一法律内的相邻条文不互换；同时核对跨规范支持条款指向。 -/
example :
    [scope.reading.source, designation.reading.source, biennial.reading.source,
      annual.reading.source, duties.reading.source].map (·.provision.article) = [2, 52, 4, 37, 54] ∧
    scope.reading.supporting.map (·.source.provision.article) = [19] ∧
    designation.reading.supporting.map (·.source.provision.article) = [12] ∧
    duties.reading.supporting.map (·.source.provision.article) = [52, 4, 37] := by decide

end CnLaw.Semantics.PersonalInformation.PeriodicAudit

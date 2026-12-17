import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国引渡法》请求条件、复核分流与先行措施
2000-12-28 公布施行。https://www.fuxin.gov.cn/content/2020/401131.html
第7至9条逐罪查条件并区分两种拒绝事由。第26、28、29条查复核及报送。
第31条查国内引渡拘留，第48条查向外国请求先行措施。均以条文指定机关
和请求方向为类型所述场景。事实未核定用未决，否定只针对所查根据。
-/

namespace CnLaw.Semantics.Extradition.RequestAssessment
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值否定的确证条件"]
private theorem negative (x : FactStatus) :
    x.not = .established ↔ x = .negated := by cases x <;> decide

/-! ## 第7条，同一请求中逐罪核对。 -/

/-- 单方法律下可判的有期徒刑上限（足月）与其他更重刑罚的可能性。
无此种刑罚用零，不能核定月数用 none。 -/
@[legal_model] structure Exposure where
  months : Option Nat
  heavier : FactStatus

@[legal_model] def reaches (minimum : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (decide (minimum ≤ n))

@[legal_model] def sufficient (e : Exposure) : FactStatus :=
  (reaches 12 e.months).or e.heavier

/-- 左支为提起刑事诉讼（中国、请求国），右支为执行刑罚（提出时余刑足月数）。
外层 none 代表目的未核，内层 none 代表刑期未核。 -/
@[legal_model] abbrev Sentence := Option (Sum (Exposure × Exposure) (Option Nat))

@[legal_model] def penalty : LegalModel (Sentence → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 7 "1.2"
        "（二）为了提起刑事诉讼而请求引渡的，根据中华人民共和国法律和请求国法律，对于引渡请求所指的犯罪均可判处一年以上有期徒刑或者其他更重的刑罚；为了执行刑罚而请求引渡的，在提出引渡请求时，被请求引渡人尚未服完的刑期至少为六个月。"
     methods := [.literal]
     conclusion := "提起诉讼时两国各自须达到一年或可判其他更重刑罚。执行时只比较提出时的余刑。"
     scopeNote := "以上和至少均含本数。刑量按足月比较，一年为十二个月，不推算日历日期。"
     externalFacts := ["请求目的、两国可判刑罚及提出请求时剩余刑期。"] },
   fun
   | none => .undetermined
   | some (.inl (cn, foreign)) => (sufficient cn).and (sufficient foreign)
   | some (.inr rest) => reaches 6 rest⟩

private theorem reaches_iff (m : Nat) (n : Option Nat) :
    reaches m n = .established ↔ ∃ k, n = some k ∧ m ≤ k := by
  cases n with
  | none => simp [reaches]
  | some k =>
    by_cases h : m ≤ k <;> simp [reaches, h, FactStatus.ofBool]

theorem prosecution_iff (a b : Exposure) :
    penalty.expected (some (.inl (a,b))) = .established ↔
      ((∃ n, a.months = some n ∧ 12 ≤ n) ∨ a.heavier = .established) ∧
      ((∃ n, b.months = some n ∧ 12 ≤ n) ∨ b.heavier = .established) := by
  simp only [penalty, sufficient, FactStatus.and_eq_established_iff, either, reaches_iff]

theorem enforcement_iff (n : Option Nat) :
    penalty.expected (some (.inr n)) = .established ↔ ∃ k, n = some k ∧ 6 ≤ k :=
  reaches_iff 6 n

theorem sentence_edges (b : Exposure) (n : Nat) :
    penalty.expected (some (.inl (⟨some 11,.negated⟩, b))) = .negated ∧
    penalty.expected (some (.inl (⟨some (12+n),.negated⟩, b))) = sufficient b ∧
    penalty.expected (some (.inl (⟨none,.negated⟩, b))) = FactStatus.undetermined.and (sufficient b) ∧
    penalty.expected (some (.inr (some 5))) = .negated ∧
    penalty.expected (some (.inr (some (6+n)))) = .established ∧
    penalty.expected (some (.inr none)) = .undetermined ∧
    penalty.expected none = .undetermined := by
  have h : sufficient ⟨some (12+n),.negated⟩ = .established := by
    simp [sufficient, reaches, Nat.le_add_right]
    rfl
  change _ ∧ (sufficient ⟨some (12+n),.negated⟩).and (sufficient b) = _ ∧ _
  rw [h, FactStatus.established_and]
  exact ⟨rfl, rfl, rfl, rfl, reaches_iff _ _ |>.mpr ⟨_,rfl,Nat.le_add_right _ _⟩, rfl, rfl⟩

@[legal_model] structure Count where
  crimeInChina : FactStatus
  crimeAbroad : FactStatus
  sentence : Sentence

@[legal_model] def dual : LegalModel (Count → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 7 "1.1"
        "（一）引渡请求所指的行为，依照中华人民共和国法律和请求国法律均构成犯罪；"
     methods := [.literal]
     conclusion := "同一行为在两国均须构成犯罪。"
     scopeNote := "两国分别核定，不要求罪名相同。" },
   fun c => c.crimeInChina.and c.crimeAbroad⟩

@[legal_model] def qualifies : LegalModel (Count → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 7 "1"
        "外国向中华人民共和国提出的引渡请求必须同时符合下列条件，才能准予引渡："
     supporting := [⟨dual.reading.source, .relatedProvision, "双重犯罪。"⟩,
       ⟨penalty.reading.source, .relatedProvision, "依目的查刑罚。"⟩]
     methods := [.literal]
     conclusion := "单罪须同时具备两项条件。"
     scopeNote := "只判本条门槛，其他拒绝事由另查。" },
   fun c => (dual.expected c).and (penalty.expected c.sentence)⟩

/-- 目标罪与同一请求中的其余各罪分开，空列表自然回到单罪。 -/
@[legal_model] def covered : LegalModel (Count → List Count → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 7 "2"
        "对于引渡请求中符合前款第一项规定的多种犯罪，只要其中有一种犯罪符合前款第二项的规定，就可以对上述各种犯罪准予引渡。"
     supporting := [⟨qualifies.reading.source, .relatedProvision, "逐罪检验。"⟩]
     methods := [.systematic, .literal]
     conclusion := "只有满足双重犯罪的罪能分享刑罚门槛，提供门槛的罪也须满足双重犯罪。"
     scopeNote := "只判断目标罪能否通过第七条，不作准予决定。" },
   fun c others => (dual.expected c).and
     (others.foldr (fun d acc => (qualifies.expected d).or acc) (penalty.expected c.sentence))⟩

theorem coverage_iff (c : Count) (others : List Count) :
    covered.expected c others = .established ↔
      (c.crimeInChina = .established ∧ c.crimeAbroad = .established) ∧
      (penalty.expected c.sentence = .established ∨
        ∃ d ∈ others, dual.expected d = .established ∧ penalty.expected d.sentence = .established) := by
  induction others with
  | nil => simp [covered, dual, FactStatus.and_eq_established_iff]
  | cons d ds ih =>
    simp only [covered, List.foldr_cons, FactStatus.and_eq_established_iff, either,
      qualifies, dual, List.mem_cons] at *
    grind

example :
    let c : Count := ⟨.established,.established,some (.inr (some 5))⟩
    let d : Count := ⟨.established,.established,some (.inr (some 6))⟩
    covered.expected c [d] = .established ∧
    covered.expected c [{d with crimeAbroad := .negated}] = .negated := by decide

/-! ## 第8、9条。分别查明两类事由，不能用裁量覆盖强制拒绝。 -/

@[legal_model, legal_non_action] inductive Bar where
  | citizen | disposed | political | discrimination | military | immunity | abuse | absent
  deriving DecidableEq

@[legal_model] def bars : LegalModel (List Bar) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1"
        "外国向中华人民共和国提出的引渡请求，有下列情形之一的，应当拒绝引渡："
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1.1"
        "（一）根据中华人民共和国法律，被请求引渡人具有中华人民共和国国籍的；", .relatedProvision, "中国国籍。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1.2"
        "（二）在收到引渡请求时，中华人民共和国的司法机关对于引渡请求所指的犯罪已经作出生效判决，或者已经终止刑事诉讼程序的；", .relatedProvision, "收件时的中国司法处理。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1.3"
        "（三）因政治犯罪而请求引渡的，或者中华人民共和国已经给予被请求引渡人受庇护权利的；", .relatedProvision, "政治犯罪或已给予庇护。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1.4"
        "（四）被请求引渡人可能因其种族、宗教、国籍、性别、政治见解或者身份等方面的原因而被提起刑事诉讼或者执行刑罚，或者被请求引渡人在司法程序中可能由于上述原因受到不公正待遇的；", .relatedProvision, "歧视风险。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1.5"
        "（五）根据中华人民共和国或者请求国法律，引渡请求所指的犯罪纯属军事犯罪的；", .relatedProvision, "任一方法律认定纯属军事犯罪。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1.6"
        "（六）根据中华人民共和国或者请求国法律，在收到引渡请求时，由于犯罪已过追诉时效期限或者被请求引渡人已被赦免等原因，不应当追究被请求引渡人的刑事责任的；", .relatedProvision, "收件时任一法下不应追责。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1.7"
        "（七）被请求引渡人在请求国曾经遭受或者可能遭受酷刑或者其他残忍、不人道或者有辱人格的待遇或者处罚的；", .relatedProvision, "既往遭受或将来风险。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 8 "1.8"
        "（八）请求国根据缺席判决提出引渡请求的。但请求国承诺在引渡后对被请求引渡人给予在其出庭的情况下进行重新审判机会的除外。", .relatedProvision, "缺席判决及例外。"⟩]
     methods := [.literal]
     conclusion := "逐项核定八种事由，任一项即足。"
     scopeNote := "第四、六项的开放原因由外部评价。" },
   [.citizen,.disposed,.political,.discrimination,.military,.immunity,.abuse,.absent]⟩

@[legal_model] def barTerms : LegalModel.EnumerationMapping bars :=
  { entries := [("具有中华人民共和国国籍", [.citizen]), ("已经作出生效判决，或者已经终止刑事诉讼程序", [.disposed]),
      ("因政治犯罪而请求引渡的，或者中华人民共和国已经给予被请求引渡人受庇护权利", [.political]),
      ("种族、宗教、国籍、性别、政治见解或者身份等方面的原因", [.discrimination]),
      ("纯属军事犯罪", [.military]), ("不应当追究被请求引渡人的刑事责任", [.immunity]),
      ("曾经遭受或者可能遭受酷刑或者其他残忍、不人道或者有辱人格的待遇或者处罚", [.abuse]),
      ("根据缺席判决提出引渡请求", [.absent])] }

@[legal_model] structure Risks where
  chinese : FactStatus
  finalJudgment : FactStatus
  proceedingsEnded : FactStatus
  politicalCrime : FactStatus
  asylum : FactStatus
  discriminatoryProsecutionOrPunishment : FactStatus
  unfairTreatmentOnSameGrounds : FactStatus
  militaryChina : FactStatus
  militaryRequester : FactStatus
  barredChina : FactStatus
  barredRequester : FactStatus
  pastAbuse : FactStatus
  possibleAbuse : FactStatus
  absentJudgment : FactStatus
  retrialInPersonPromised : FactStatus

@[legal_model] def ground (r : Risks) : Bar → FactStatus
  | .citizen => r.chinese
  | .disposed => r.finalJudgment.or r.proceedingsEnded
  | .political => r.politicalCrime.or r.asylum
  | .discrimination => r.discriminatoryProsecutionOrPunishment.or r.unfairTreatmentOnSameGrounds
  | .military => r.militaryChina.or r.militaryRequester
  | .immunity => r.barredChina.or r.barredRequester
  | .abuse => r.pastAbuse.or r.possibleAbuse
  | .absent => r.absentJudgment.and r.retrialInPersonPromised.not

@[legal_model] def mandatory : LegalModel (Risks → FactStatus) :=
  ⟨{ bars.reading with
     conclusion := "引渡后本人出庭重审机会的承诺只排除第八项，不消除其他拒绝义务。"
     externalFacts := ["各项依引文的主体、时点和原因独立核定。风险事实指法定可能性已成立。"] },
   fun r => bars.expected.foldr (fun b acc => (ground r b).or acc) .negated⟩

theorem mandatory_iff (r : Risks) :
    mandatory.expected r = .established ↔
      r.chinese = .established ∨ r.finalJudgment = .established ∨ r.proceedingsEnded = .established ∨
      r.politicalCrime = .established ∨ r.asylum = .established ∨
      r.discriminatoryProsecutionOrPunishment = .established ∨
      r.unfairTreatmentOnSameGrounds = .established ∨ r.militaryChina = .established ∨
      r.militaryRequester = .established ∨ r.barredChina = .established ∨
      r.barredRequester = .established ∨ r.pastAbuse = .established ∨ r.possibleAbuse = .established ∨
      (r.absentJudgment = .established ∧ r.retrialInPersonPromised = .negated) := by
  simp [mandatory, bars, ground, either, FactStatus.and_eq_established_iff, negative, or_assoc]

theorem promise_limited (r : Risks) :
    mandatory.expected {r with chinese := .established, retrialInPersonPromised := .established} =
      .established := by
  apply (mandatory_iff _).mpr
  exact .inl rfl

example (p : FactStatus) :
    mandatory.expected ⟨.negated,.negated,.negated,.negated,.negated,.negated,.negated,
      .negated,.negated,.negated,.negated,.negated,.negated,.established,p⟩ = p.not := by
  cases p <;> decide

@[legal_model, legal_non_action] inductive Discretion where
  | domestic | humanitarian
  deriving DecidableEq

@[legal_model] def reasons : LegalModel (List Discretion) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 9 "1"
        "外国向中华人民共和国提出的引渡请求，有下列情形之一的，可以拒绝引渡："
     supporting := [⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 9 "1.1"
        "（一）中华人民共和国对于引渡请求所指的犯罪具有刑事管辖权，并且对被请求引渡人正在进行刑事诉讼或者准备提起刑事诉讼的；", .relatedProvision, "管辖及诉讼状态。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 9 "1.2"
        "（二）由于被请求引渡人的年龄、健康等原因，根据人道主义原则不宜引渡的。", .relatedProvision, "人道主义判断。"⟩]
     methods := [.literal]
     conclusion := "两项是独立的裁量根据。"
     scopeNote := "有根据也不推定已行使裁量。" }, [.domestic,.humanitarian]⟩

@[legal_model] def reasonTerms : LegalModel.EnumerationMapping reasons :=
  { entries := [("具有刑事管辖权，并且对被请求引渡人正在进行刑事诉讼或者准备提起刑事诉讼", [.domestic]),
                ("根据人道主义原则不宜引渡", [.humanitarian])] }

@[legal_model] def discretionary :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ reasons.reading with
     conclusion := "本国管辖须结合正在诉讼或准备起诉。人道主义不宜引渡可单独成立。"
     externalFacts := ["中国刑事管辖权、正在诉讼、准备起诉、因年龄健康等原因依人道主义原则不宜引渡。"] },
   fun jurisdiction ongoing planned humanitarian =>
     reasons.expected.foldr (fun reason acc =>
       match reason with
       | .domestic => (jurisdiction.and (ongoing.or planned)).or acc
       | .humanitarian => humanitarian.or acc) .negated⟩

theorem discretion_iff (j o p h : FactStatus) :
    discretionary.expected j o p h = .established ↔
      (j = .established ∧ (o = .established ∨ p = .established)) ∨ h = .established := by
  simp [discretionary, reasons, either, FactStatus.and_eq_established_iff]

example : discretionary.expected .negated .negated .established .negated = .negated := by decide

/-! ## 第26、28、29条，复核评价、实际裁定、送交与接收分开。 -/

@[legal_model] def reviewer : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 26 "1" "最高人民法院"
     methods := [.literal]
     conclusion := "复核机关取最高人民法院的既有身份。"
     scopeNote := "限复核高级人民法院的裁定。" }, [supremeCourtOrgId]⟩

@[legal_model] def reviewerTerm : LegalModel.EnumerationMapping reviewer :=
  { entries := [("最高人民法院", [supremeCourtOrgId])] }

@[legal_model, legal_organization_use] def reviewerRef : OrganizationReferences reviewerTerm :=
  ⟨fun id => some (.organization id)⟩

/-- 依次为应核准、可撤销发回、可直接变更。两个许可不代表同时采取。 -/
@[legal_model] def review : LegalModel (OrgId → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 26 "1"
        "最高人民法院复核高级人民法院的裁定，应当根据下列情形分别处理："
     supporting := [⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 26 "1.1"
        "（一）认为高级人民法院作出的裁定符合本法和引渡条约规定的，应当对高级人民法院的裁定予以核准；", .relatedProvision, "核准义务。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 26 "1.2"
        "（二）认为高级人民法院作出的裁定不符合本法和引渡条约规定的，可以裁定撤销，发回原审人民法院重新审查，也可以直接作出变更的裁定。", .relatedProvision, "不符合时有两条路径。"⟩]
     methods := [.literal]
     conclusion := "以最高人民法院对原裁定是否符合本法和引渡条约的判断分流，不能由原裁定结果推知。"
     scopeNote := "不替代复核。机关不符时三项均未定。"
     externalFacts := ["复核机关及其对原裁定的合规评价。"] },
   fun actor conforms =>
     if reviewer.expected.contains actor then (conforms, conforms.not, conforms.not)
     else (.undetermined,.undetermined,.undetermined)⟩

theorem review_fork (actor : OrgId) :
    (review.expected actor .established = (.established,.negated,.negated) ∧
     review.expected actor .negated = (.negated,.established,.established)) ↔
      actor = supremeCourtOrgId := by
  simp [review, reviewer]
  split <;> simp_all [FactStatus.not]

/-- 已核定为最高人民法院本轮复核。finalRuling 指已核准或变更，发回为否。
eligible 记录该核准或变更裁定的内容，received 指外交部已接到该裁定。 -/
@[legal_model] structure Record where
  finalRuling : FactStatus
  eligible : FactStatus
  received : FactStatus

/-- 送交前已完整经过的计期日数，送交日在第一个计期日时为零。 -/
@[legal_model] def delivery : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 28 "1"
        "最高人民法院作出核准或者变更的裁定后，应当在作出裁定之日起七日内将裁定书送交外交部，并同时送达被请求引渡人。"
     methods := [.literal]
     conclusion := "作出核准或变更裁定后，送交外交部须在七日内，且同时送达本人。"
     scopeNote := "核对实际送交是否合规。日序从裁定作出起依法核定，不推定外交部收到时间。"
     externalFacts := ["送交前已过计期日数，同时送达被请求引渡人。"] },
   fun elapsed simultaneous =>
     match elapsed with
     | none => .undetermined
     | some n => (FactStatus.ofBool (decide (n < 7))).and simultaneous⟩

theorem delivery_iff (n : Option Nat) (s : FactStatus) :
    delivery.expected n s = .established ↔
      (∃ k, n = some k ∧ k ≤ 6) ∧ s = .established := by
  cases n with
  | none => simp [delivery]
  | some k =>
    by_cases h : k < 7 <;> simp [delivery, FactStatus.and_eq_established_iff,
      h, FactStatus.ofBool] <;> omega

theorem delivery_edges (s : FactStatus) :
    delivery.expected (some 5) s = s ∧ delivery.expected (some 6) s = s ∧
    delivery.expected (some 7) s = .negated ∧ delivery.expected none s = .undetermined := by
  cases s <;> decide

@[legal_model] def recipient : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 29 "2" "国务院"
     methods := [.literal]
     conclusion := "外交部报送对象为国务院。"
     scopeNote := "只核对报送对象，不推断后续授权。" }, [stateCouncilOrgId]⟩

@[legal_model] def recipientTerm : LegalModel.EnumerationMapping recipient :=
  { entries := [("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def recipientRef : OrganizationReferences recipientTerm :=
  ⟨fun id => some (.organization id)⟩

/-- 依次为本轮应向所查机关报请决定、应及时通知请求国。
不引渡的通知仅指第一款，第三款的决定另有触发事实。 -/
@[legal_model] def referral : LegalModel (Record → OrgId → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 29 "2"
        "外交部接到最高人民法院符合引渡条件的裁定后，应当报送国务院决定是否引渡。"
     supporting := [⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 29 "1"
        "外交部接到最高人民法院不引渡的裁定后，应当及时通知请求国。", .relatedProvision, "不引渡时通知。"⟩,
       ⟨delivery.reading.source, .relatedProvision, "核准或变更后送交。"⟩,
       ⟨review.reading.source, .relatedProvision, "本轮发回尚无此类裁定。"⟩]
     methods := [.literal,.systematic]
     conclusion := "外交部接到符合条件的裁定才报国务院决定，接到不引渡裁定则通知请求国。"
     scopeNote := "不判是否实际准予。发回却记为已收到核准或变更裁定时保留未决。"
     externalFacts := ["实际裁定、内容、外交部接收状态和拟报机关。无裁定时内容栏不适用。"] },
   fun r dest =>
     if r.finalRuling = .negated ∧ r.received = .established then
       (.undetermined,.undetermined)
     else
       let ready := r.finalRuling.and r.received
       ((ready.and r.eligible).and (.ofBool (recipient.expected.contains dest)),
         ready.and r.eligible.not)⟩

theorem referral_iff (r : Record) (dest : OrgId) :
    ( (referral.expected r dest).1 = .established ↔
      (r.finalRuling = .established ∧ r.received = .established) ∧
        r.eligible = .established ∧ dest = stateCouncilOrgId) ∧
    ( (referral.expected r dest).2 = .established ↔
      (r.finalRuling = .established ∧ r.received = .established) ∧ r.eligible = .negated) := by
  by_cases hd : dest = stateCouncilOrgId <;>
    simp [referral, recipient, hd,
      FactStatus.ofBool, and_assoc] <;> split <;>
    simp_all [FactStatus.and_eq_established_iff, negative, and_assoc]

theorem remand_receipt_conflict (e : FactStatus) (dest : OrgId) :
    referral.expected ⟨.negated,e,.established⟩ dest = (.undetermined,.undetermined) := rfl

/-! ## 第31条，拘留后等待外国正式请求。 -/

/-- 从采取引渡拘留后起，连续完整经过且外交部未收到正式请求的计期日数。
在第 n 日收到只累计前 n-1 日。尚未收到则累计至观察时已届满的日数。 -/
@[legal_model] def revoke : LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 31 "2"
        "公安机关采取引渡拘留措施后三十日内外交部没有收到外国正式引渡请求的，应当撤销引渡拘留，经该外国请求，上述期限可以延长十五日。"
     methods := [.literal]
     conclusion := "外国请求只开启延长可能。实际延长十五日才将三十日改为四十五日。"
     scopeNote := "仅查本款撤销义务是否曾触发。没有请求却记为已延长时输入冲突。"
     assumptions := ["未核定延长时只在两种期限结论相同时确定结果。"]
     externalFacts := ["连续未收到正式请求的完整日数、外国请求延长、实际获延长。"] },
   fun days requested extended =>
     if requested = .negated ∧ extended = .established then .undetermined
     else
       let base := reaches 30 days
       let longer := reaches (30 + 15) days
       match requested.and extended with
       | .established => longer
       | .negated => base
       | .undetermined => if base = longer then base else .undetermined⟩

theorem detention_limits (days : Option Nat) (req : FactStatus) :
    (revoke.expected days req .negated = .established ↔ ∃ n, days = some n ∧ 30 ≤ n) ∧
    (revoke.expected days .established .established = .established ↔
      ∃ n, days = some n ∧ 45 ≤ n) := by
  cases req <;> exact ⟨reaches_iff 30 days, reaches_iff 45 days⟩

theorem detention_edges (req : FactStatus) (n : Nat) :
    revoke.expected (some 29) req .negated = .negated ∧
    revoke.expected (some (30+n)) req .negated = .established ∧
    revoke.expected (some 44) .established .established = .negated ∧
    revoke.expected (some (45+n)) .established .established = .established := by
  cases req <;> exact ⟨rfl, (reaches_iff 30 _).mpr ⟨_,rfl,Nat.le_add_right _ _⟩, rfl,
    (reaches_iff 45 _).mpr ⟨_,rfl,Nat.le_add_right _ _⟩⟩

theorem detention_unknown (req ext : FactStatus) (days : Option Nat) :
    revoke.expected none req ext = .undetermined ∧
    revoke.expected days .negated .established = .undetermined := by
  cases req <;> cases ext <;> exact ⟨rfl,rfl⟩

theorem extension_matters (n : Nat) :
    revoke.expected (some n) .established .undetermined = .undetermined ↔
      30 ≤ n ∧ n < 45 := by
  change (if reaches 30 (some n) = reaches 45 (some n) then reaches 30 (some n)
    else FactStatus.undetermined) = .undetermined ↔ _
  by_cases h : 30 ≤ n <;> by_cases g : 45 ≤ n <;>
    simp [reaches, h, g, FactStatus.ofBool] <;> omega

/-! ## 第48条，中国向外国请求先行措施。 -/

@[legal_model, legal_non_action] inductive Channel where
  | diplomatic | other
  deriving DecidableEq

@[legal_model] def channels : LegalModel (List Channel) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 48 "1"
       "外交途径或者被请求国同意的其他途径"
     methods := [.literal]
     conclusion := "外交途径单列，其他途径另查被请求国同意。"
     scopeNote := "只区分联系途径。" }, [.diplomatic,.other]⟩

@[legal_model] def channelTerms : LegalModel.EnumerationMapping channels :=
  { entries := [("外交途径",[.diplomatic]), ("被请求国同意的其他途径",[.other])] }

@[legal_model] def provisional :
    LegalModel (FactStatus → FactStatus → Option Channel → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 48 "1"
        "在紧急情况下，可以在向外国正式提出引渡请求前，通过外交途径或者被请求国同意的其他途径，请求外国对有关人员先行采取强制措施。"
     methods := [.literal]
     conclusion := "紧急且在正式请求前才适用。其他途径须被请求国同意。"
     scopeNote := "查我国请求许可，不能推导外国有义务采取措施。"
     externalFacts := ["紧急情况、尚未正式请求、联系途径、被请求国同意该其他途径。"] },
   fun urgent before route consent =>
     (urgent.and before).and (match route with
       | none => .undetermined
       | some .diplomatic => .established
       | some .other => consent)⟩

theorem provisional_iff (u b : FactStatus) (route : Option Channel) (c : FactStatus) :
    provisional.expected u b route c = .established ↔
      (u = .established ∧ b = .established) ∧
      (route = some .diplomatic ∨ (route = some .other ∧ c = .established)) := by
  rcases route with _ | (_ | _) <;> simp [provisional, FactStatus.and_eq_established_iff]

theorem unknown_channel (c : FactStatus) :
    provisional.expected .established .established none c = .undetermined ∧
    provisional.expected .established .established (some .other) c = c ∧
    provisional.expected .established .established (some .diplomatic) c = .established := by
  cases c <;> decide

-- 区分复核机关和受报机关，防止身份引用在重构时脱落。
example :
    reviewerRef.referent supremeCourtOrgId = some (.organization supremeCourtIdentity.expected) ∧
    recipientRef.referent stateCouncilOrgId = some (.organization stateCouncilIdentity.expected) :=
  ⟨rfl,rfl⟩

-- 主引和分项分别校验，防止相邻条号或项号误挂而计算结果不变。
example :
    [dual.reading, penalty.reading, qualifies.reading, covered.reading, bars.reading,
      reasons.reading, reviewer.reading, review.reading, delivery.reading, recipient.reading,
      referral.reading, revoke.reading, channels.reading, provisional.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
      [(7,"1.1"),(7,"1.2"),(7,"1"),(7,"2"),(8,"1"),(9,"1"),(26,"1"),(26,"1"),
       (28,"1"),(29,"2"),(29,"2"),(31,"2"),(48,"1"),(48,"1")] := rfl

example :
    [bars.reading, reasons.reading, review.reading, referral.reading].map
      (fun r => r.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph))) =
      [[(8,"1.1"),(8,"1.2"),(8,"1.3"),(8,"1.4"),(8,"1.5"),(8,"1.6"),(8,"1.7"),(8,"1.8")],
       [(9,"1.1"),(9,"1.2")],[(26,"1.1"),(26,"1.2")],[(29,"1"),(28,"1"),(26,"1")]] := rfl

end CnLaw.Semantics.Extradition.RequestAssessment

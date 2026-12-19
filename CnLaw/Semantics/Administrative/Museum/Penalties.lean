import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Findings.AdminRegsZ3Discoveries

/-!
《博物馆条例》（国务院令第659号，2015-02-09 公布，2015-03-20 施行）
https://xzfg.moj.gov.cn/front/law/detail?LawID=418

限已确认适用本条例的博物馆。按条款分别核对已查明事实，不推算违法所得，
不合并多项行为的处罚。金额为分，未知所得不能填零。
-/

namespace CnLaw.Semantics.Museum.Penalties

open CnLaw CnLaw.Findings.AdminRegsZ3Discoveries

@[legal_source] def businessDuty : LawSource.SourceText where
  provision := ⟨.pending "moj-418" "博物馆条例", "2015-03-20", .ordinary 19, "2"⟩
  quotation := "博物馆不得从事文物等藏品的商业经营活动。博物馆从事其他商业经营活动，不得违反办馆宗旨，不得损害观众利益。博物馆从事其他商业经营活动的具体办法由国家文物主管部门制定。"

@[legal_source] def acquisition : LawSource.SourceText where
  provision := ⟨.pending "moj-418" "博物馆条例", "2015-03-20", .ordinary 39, "1"⟩
  quotation := "博物馆取得来源不明或者来源不合法的藏品，或者陈列展览的主题、内容造成恶劣影响的，由省、自治区、直辖市人民政府文物主管部门或者有关登记管理机关按照职责分工，责令改正，有违法所得的，没收违法所得，并处违法所得2倍以上5倍以下罚款；没有违法所得的，处5000元以上2万元以下罚款；情节严重的，由登记管理机关撤销登记。"

@[legal_source] def relicTrade : LawSource.SourceText where
  provision := ⟨.pending "moj-418" "博物馆条例", "2015-03-20", .ordinary 40, "1"⟩
  quotation := "博物馆从事文物藏品的商业经营活动的，由工商行政管理部门依照有关文物保护法律、行政法规的规定处罚。"

@[legal_source] def business : LawSource.SourceText where
  provision := ⟨.pending "moj-418" "博物馆条例", "2015-03-20", .ordinary 40, "2"⟩
  quotation := "博物馆从事非文物藏品的商业经营活动，或者从事其他商业经营活动违反办馆宗旨、损害观众利益的，由省、自治区、直辖市人民政府文物主管部门或者有关登记管理机关按照职责分工，责令改正，有违法所得的，没收违法所得，并处违法所得2倍以上5倍以下罚款；没有违法所得的，处5000元以上2万元以下罚款；情节严重的，由登记管理机关撤销登记。"

/-- 后两项分别表示展览主题、内容已造成恶劣影响。 -/
@[legal_model] structure CollectionFacts where
  acquired : Bool
  unknownOrigin : Bool
  unlawfulOrigin : Bool
  themeCausedHarm : Bool
  contentCausedHarm : Bool

@[legal_model] def article39 : LegalModel (CollectionFacts → Bool) :=
  ⟨{ source := acquisition
     methods := [.literal]
     conclusion := "取得藏品须伴随来源不明或不合法。展览主题或内容造成恶劣影响可独立触发。"
     scopeNote := "来源不明是已查明的来源状态，不能用缺少输入代替。"
     externalFacts := ["同一藏品的取得及来源，展览恶劣影响及因果关系。"] },
   fun f => (f.acquired && (f.unknownOrigin || f.unlawfulOrigin)) ||
     f.themeCausedHarm || f.contentCausedHarm⟩

theorem article39_iff (f : CollectionFacts) :
    article39.expected f = true ↔
      (f.acquired ∧ (f.unknownOrigin ∨ f.unlawfulOrigin)) ∨
      f.themeCausedHarm ∨ f.contentCausedHarm := by
  simp [article39, or_assoc]

/-- 分别记录各类经营的存在。后两项限所查同一其他经营活动。 -/
@[legal_model] structure BusinessFacts where
  relics : Bool
  nonRelics : Bool
  other : Bool
  againstPurpose : Bool
  harmsVisitors : Bool

@[legal_model] def referral : LegalModel (BusinessFacts → Bool) :=
  ⟨{ source := relicTrade
     methods := [.literal]
     conclusion := "文物藏品商业经营转致文物保护规范。"
     scopeNote := "只标记转致，不判断转致后的处罚或机关变动。" },
   fun f => f.relics⟩

/-- 前项按第十九条两项禁令分别判断，后项试读为须同时违反。 -/
@[legal_model] def article40 : LegalModel (BusinessFacts → Bool × Bool) :=
  ⟨{ source := business
     methods := [.literal, .systematic]
     supporting := [⟨businessDuty, .relatedProvision, "两处不得分别约束其他经营活动。"⟩,
                    ⟨relicTrade, .relatedProvision, "文物藏品的经营另有转致。"⟩]
     conclusion := "非文物藏品经营独立触发。其他经营分别检验任一违反和两者兼具。"
     scopeNote := "两种读法仅供核对，未认定已有执法分歧。"
     externalFacts := ["经营对象分类、其他经营与办馆宗旨的关系和观众利益受损情况。"] },
   fun f => (f.nonRelics || (f.other && (f.againstPurpose || f.harmsVisitors)),
             f.nonRelics || (f.other && f.againstPurpose && f.harmsVisitors))⟩

@[legal_model] def readings : LegalModel (Interpretation.Candidate BusinessFacts ×
    Interpretation.Candidate BusinessFacts) :=
  ⟨{ source := business
     methods := [.literal, .systematic]
     supporting := [⟨businessDuty, .relatedProvision, "区分义务违反与罚则触发。"⟩]
     conclusion := "对其他经营的并列要件保留两种待核假设。"
     scopeNote := "只比较第四十条第二款，不自动选择。" },
   ({ id := "either-duty"
      provisionId := "moj-418:2015-03-20:40.2"
      methods := [.systematic]
      basis := { kind := .adminRegulation, sourceTitle := "博物馆条例第十九条第二款与第四十条第二款" }
      status := .unverified
      applies := fun f => f.other
      holds := fun f => (article40.expected f).1 },
    { id := "both-elements"
      provisionId := "moj-418:2015-03-20:40.2"
      methods := [.literal]
      basis := { kind := .adminRegulation, sourceTitle := "博物馆条例第四十条第二款" }
      status := .unverified
      applies := fun f => f.other
      holds := fun f => (article40.expected f).2 })⟩

/-- 单查其他经营时，分别给出两种假设的肯定条件，避免只检出分歧而颠倒读法。 -/
theorem other_business (r p h : Bool) :
    let f : BusinessFacts := ⟨r, false, true, p, h⟩
    (readings.expected.1.holds f ↔ p ∨ h) ∧
    (readings.expected.2.holds f ↔ p ∧ h) := by
  change ((p || h) = true ↔ p ∨ h) ∧ ((p && h) = true ↔ p ∧ h)
  simp

theorem business_split (f : BusinessFacts) :
    (article40.expected f).1 ≠ (article40.expected f).2 ↔
      f.nonRelics = false ∧ f.other = true ∧ f.againstPurpose ≠ f.harmsVisitors := by
  obtain ⟨r,n,o,p,h⟩ := f
  cases n <;> cases o <;> cases p <;> cases h <;> decide +revert

theorem relics_only (p h : Bool) :
    let f : BusinessFacts := ⟨true, false, false, p, h⟩
    referral.expected f = true ∧ article40.expected f = (false, false) := by
  exact ⟨rfl, rfl⟩

/-- 共同罚款幅度，单列没收，避免把没收计入罚款倍数。 -/
@[legal_model] def fine : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := acquisition
     methods := [.literal]
     supporting := [⟨business, .relatedProvision, "第四十条第二款规定相同幅度。"⟩]
     conclusion := "零所得罚五千至二万元，任何正所得均罚二至五倍，两端含本数。"
     scopeNote := "限已触发相应条款时的条文幅度，未代入个案裁量、减免或其他法律效果。"
     externalFacts := ["核定违法所得，单位为分。"] },
   zeroFallbackRangeFen 500000 2000000 2 5⟩

@[legal_model] structure Measures where
  correction : Bool
  confiscatedFen : Nat
  fineFen : Nat × Nat
  revokeRegistration : Bool
  deriving DecidableEq

@[legal_model] def measuresFor : LegalModel (Bool → Nat → Bool → Option Measures) :=
  ⟨{ source := acquisition
     methods := [.literal]
     supporting := [⟨business, .relatedProvision, "共同的改正、没收、罚款及严重情节后果。"⟩]
     conclusion := "触发即责令改正并处罚款，有所得还没收所得，严重时由登记管理机关撤销登记。"
     scopeNote := "逐条适用。无结果仅指本分支未触发。"
     externalFacts := ["对应条款触发结果、核定所得和情节是否严重。"] },
   fun triggered g serious =>
     if triggered then some ⟨true, g, fine.expected g, serious⟩ else none⟩

theorem no_measures_iff (t s : Bool) (g : Nat) :
    measuresFor.expected t g s = none ↔ t = false := by
  cases t <;> simp [measuresFor]

theorem measures_exact (g : Nat) (s : Bool) :
    measuresFor.expected true g s =
      some ⟨true, g, if g = 0 then (500000, 2000000) else (2*g, 5*g), s⟩ := by
  rfl

theorem non_relic_measures (r o p h s : Bool) (g : Nat) :
    let f : BusinessFacts := ⟨r, true, o, p, h⟩
    measuresFor.expected (article40.expected f).1 g s = some ⟨true, g, fine.expected g, s⟩ ∧
    measuresFor.expected (article40.expected f).2 g s = some ⟨true, g, fine.expected g, s⟩ := by
  exact ⟨rfl, rfl⟩

/-- 共同金额存在的充要条件。零与自身比较也保留。 -/
theorem shared_fine_iff (g : Nat) :
    (∃ x : Nat, (fine.expected g).1 ≤ x ∧ x ≤ (fine.expected g).2 ∧
      (fine.expected 0).1 ≤ x ∧ x ≤ (fine.expected 0).2) ↔
      g = 0 ∨ (100000 ≤ g ∧ g ≤ 1000000) := by
  by_cases hz : g = 0
  · subst g
    exact iff_of_true ⟨500000, by decide⟩ (Or.inl rfl)
  constructor
  · rintro ⟨x, hx⟩
    have hg : 100000 ≤ g := by
      apply Nat.le_of_not_gt
      intro h
      have hlt : (fine.expected g).2 < (fine.expected 0).1 :=
        museumReg_art39_art40_complete_inversion g (by omega) h
      omega
    simp [fine, zeroFallbackRangeFen, hz] at hx
    omega
  · intro h
    refine ⟨max (2*g) 500000, ?_⟩
    simp [fine, zeroFallbackRangeFen, hz]
    omega

/-- 罚款下限、上限分别与零档对应端点比较，严格小于不含相等。 -/
theorem endpoint_drops (g : Nat) :
    ((fine.expected g).1 < (fine.expected 0).1 ↔ 0 < g ∧ g < 250000) ∧
    ((fine.expected g).2 < (fine.expected 0).2 ↔ 0 < g ∧ g < 400000) := by
  by_cases h : g = 0 <;> simp [fine, zeroFallbackRangeFen, h] <;> omega

/-- 仅作金额相加，未计其他后果，不能据此比较个案处罚轻重。 -/
theorem confiscation_plus_max (g : Nat) (s : Bool) (m : Measures)
    (hm : measuresFor.expected true g s = some m) :
    m.confiscatedFen + m.fineFen.2 < (fine.expected 0).1 ↔ 0 < g ∧ g ≤ 83333 := by
  rw [measures_exact] at hm
  obtain rfl := Option.some.inj hm
  change _ < 500000 ↔ _
  split <;> simp <;> omega

example : measuresFor.expected (article39.expected ⟨false,true,false,false,false⟩) 1 true =
    none := by decide

example : measuresFor.expected (article39.expected ⟨false,false,false,false,true⟩) 1 true =
    some ⟨true, 1, (2,5), true⟩ := by decide

example :
    let f : BusinessFacts := ⟨false,false,true,false,true⟩
    measuresFor.expected (article40.expected f).1 0 false =
      some ⟨true, 0, (500000,2000000), false⟩ ∧
    measuresFor.expected (article40.expected f).2 0 false = none := by decide

example : (fine.expected 99999).2 = 499995 ∧ (fine.expected 100000).2 = 500000 ∧
    (fine.expected 100001).2 = 500005 ∧ (fine.expected 1000000).1 = 2000000 ∧
    (fine.expected 1000001).1 = 2000002 := by decide

theorem referral_iff (f : BusinessFacts) :
    referral.expected f = true ↔ f.relics = true := by rfl

theorem business_iff (f : BusinessFacts) :
    ((article40.expected f).1 = true ↔ f.nonRelics = true ∨
      (f.other = true ∧ (f.againstPurpose = true ∨ f.harmsVisitors = true))) ∧
    ((article40.expected f).2 = true ↔ f.nonRelics = true ∨
      (f.other = true ∧ f.againstPurpose = true ∧ f.harmsVisitors = true)) := by
  simp [article40, and_assoc]

theorem candidate_directions (f : BusinessFacts) :
    (readings.expected.1.applies f ↔ f.other = true) ∧
    (readings.expected.2.applies f ↔ f.other = true) ∧
    (readings.expected.1.holds f ↔ (article40.expected f).1 = true) ∧
    (readings.expected.2.holds f ↔ (article40.expected f).2 = true) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

example : referral.expected ⟨true, true, false, false, false⟩ = true ∧
    article40.expected ⟨false, false, false, true, true⟩ = (false, false) := by decide

end CnLaw.Semantics.Museum.Penalties

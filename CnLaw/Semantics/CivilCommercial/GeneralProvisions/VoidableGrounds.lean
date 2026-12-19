import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百四十七、一百四十八、一百五十一条：重大误解、一方欺诈与显失公平的可撤销事由

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百四十七条、第一百四十八条、第一百五十一条：
基于重大误解实施的民事法律行为；一方以欺诈手段使对方在违背真实意思的情况下实施民事法律行为；
一方利用对方处于危困状态、缺乏判断能力等情形致使民事法律行为成立时显失公平。

本模块只核三类可撤销事由的法定要件与撤销权成立；重大误解“重大”、误解对象、欺诈故意、
违背真实意思、危困状态、缺乏判断能力、显失公平及个案举证由外部事实或审理者核定。
第三人欺诈（第149条）、胁迫（第150条）、撤销权除斥期间（第152条）另见既有模块，不重复。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.VoidableGrounds

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三项强三值合取不成立的充要条件"]
private theorem all3_negated_iff (a b c : FactStatus) :
    FactStatus.all [a, b, c] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

@[legal_auxiliary "四项强三值合取不成立的充要条件"]
private theorem all4_negated_iff (a b c d : FactStatus) :
    FactStatus.all [a, b, c, d] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 一、第一百四十七条：重大误解 -/

@[legal_model] structure MistakeFacts where
  /-- 是否存在对民事法律行为内容的误解。 -/
  misunderstanding : FactStatus
  /-- 误解是否达到“重大”程度。 -/
  materialMistake : FactStatus
  /-- 民事法律行为是否基于该重大误解实施。 -/
  basedOnMistake : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art147Mistake :
    LegalModel (MistakeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 147 "1"
       "基于重大误解实施的民事法律行为，行为人有权请求人民法院或者仲裁机构予以撤销。"
     methods := [.literal]
     conclusion := "存在误解、误解达到重大程度且民事法律行为基于该重大误解实施的，行为人取得撤销权；任一要件不成立即不成立本条撤销权。"
     scopeNote := "只核第一百四十七条重大误解可撤销事由；误解对象、重大性标准、利用误解与撤销程序由外部事实或审理者核定。"
     externalFacts := ["是否存在误解，误解是否重大，民事法律行为是否基于该误解实施。"] },
   fun f => FactStatus.all [f.misunderstanding, f.materialMistake, f.basedOnMistake]⟩

theorem art147_mistake_iff (f : MistakeFacts) :
    art147Mistake.expected f = .established ↔
      f.misunderstanding = .established ∧ f.materialMistake = .established ∧
        f.basedOnMistake = .established := by
  unfold art147Mistake
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]

theorem art147_mistake_exact (f : MistakeFacts) :
    art147Mistake.expected f =
      FactStatus.all [f.misunderstanding, f.materialMistake, f.basedOnMistake] := rfl

theorem art147_mistake_negated_iff (f : MistakeFacts) :
    art147Mistake.expected f = .negated ↔
      f.misunderstanding = .negated ∨ f.materialMistake = .negated ∨
        f.basedOnMistake = .negated := by
  simp [art147Mistake, all3_negated_iff]

theorem art147_mistake_edges :
    art147Mistake.expected ⟨.established, .established, .established⟩ = .established ∧
    art147Mistake.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art147Mistake.expected ⟨.established, .established, .negated⟩ = .negated := by
  decide

/-! ## 二、第一百四十八条：一方欺诈 -/

@[legal_model] structure FraudByPartyFacts where
  /-- 一方实施欺诈手段。 -/
  fraudByParty : FactStatus
  /-- 使对方在违背真实意思的情况下实施民事法律行为。 -/
  againstTrueIntent : FactStatus
  /-- 民事法律行为已实施。 -/
  juristicActPerformed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art148PartyFraud :
    LegalModel (FraudByPartyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 148 "1"
       "一方以欺诈手段，使对方在违背真实意思的情况下实施的民事法律行为，受欺诈方有权请求人民法院或者仲裁机构予以撤销。"
     methods := [.literal]
     conclusion := "一方实施欺诈手段、使对方在违背真实意思的情况下实施民事法律行为并已实施的，受欺诈方取得撤销权；三项须同时成立。"
     scopeNote := "只核第一百四十八条一方欺诈；第三人欺诈（第一百四十九条）另见 Existing ThirdPartyFraudVoidable，欺诈故意与因果认定由外部核定。"
     externalFacts := ["是否一方实施欺诈手段，是否使对方违背真实意思，民事法律行为是否已实施。"] },
   fun f => FactStatus.all [f.fraudByParty, f.againstTrueIntent, f.juristicActPerformed]⟩

theorem art148_party_fraud_iff (f : FraudByPartyFacts) :
    art148PartyFraud.expected f = .established ↔
      f.fraudByParty = .established ∧
        f.againstTrueIntent = .established ∧
        f.juristicActPerformed = .established := by
  unfold art148PartyFraud
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]

theorem art148_party_fraud_exact (f : FraudByPartyFacts) :
    art148PartyFraud.expected f =
      FactStatus.all [f.fraudByParty, f.againstTrueIntent,
        f.juristicActPerformed] := rfl

theorem art148_party_fraud_negated_iff (f : FraudByPartyFacts) :
    art148PartyFraud.expected f = .negated ↔
      f.fraudByParty = .negated ∨ f.againstTrueIntent = .negated ∨
        f.juristicActPerformed = .negated := by
  simp [art148PartyFraud, all3_negated_iff]

theorem art148_party_fraud_edges :
    art148PartyFraud.expected ⟨.established, .established, .established⟩ = .established ∧
    art148PartyFraud.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art148PartyFraud.expected ⟨.established, .negated, .established⟩ = .negated := by
  decide

/-! ## 三、第一百五十一条：显失公平 -/

@[legal_model] structure UnfairnessFacts where
  /-- 一方利用对方处于危困状态。 -/
  exploitsDistress : FactStatus
  /-- 一方利用对方缺乏判断能力。 -/
  exploitsLackOfJudgment : FactStatus
  /-- 利用行为致使民事法律行为成立时显失公平的因果关系。 -/
  exploitationCausedUnfairness : FactStatus
  /-- 民事法律行为成立时显失公平。 -/
  manifestlyUnfairAtFormation : FactStatus
  /-- 民事法律行为已实施。 -/
  juristicActPerformed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art151Unfairness :
    LegalModel (UnfairnessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 151 "1"
       "一方利用对方处于危困状态、缺乏判断能力等情形，致使民事法律行为成立时显失公平的，受损害方有权请求人民法院或者仲裁机构予以撤销。"
     methods := [.literal]
     conclusion := "一方利用对方处于危困状态或者缺乏判断能力等情形，且该利用行为致使民事法律行为成立时显失公平，民事法律行为已实施的，受损害方取得撤销权；利用行为、因果关系、成立时显失公平与已实施须同时成立。"
     scopeNote := "只核第一百五十一条危困状态、缺乏判断能力两项明列情形、利用行为与成立时显失公平之间的因果关系及显失公平；‘等情形’的其他利用情形不在本模型列举，显失公平的判断由审理者核定；本模型只判断事由/撤销权是否成立，不判断除斥期间后权利是否存续或是否实际撤销。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 151 "1"
         "一方利用对方处于危困状态、缺乏判断能力等情形，致使民事法律行为成立时显失公平的，受损害方有权请求人民法院或者仲裁机构予以撤销。",
         .relatedProvision, "同款列举危困状态与缺乏判断能力，并以等情形保留开放范围。"⟩]
     externalFacts := ["是否利用对方危困状态或缺乏判断能力，利用行为是否致使民事法律行为成立时显失公平，是否在民事法律行为成立时显失公平，民事法律行为是否已实施。"] },
   fun f =>
     let abuse := f.exploitsDistress.or f.exploitsLackOfJudgment
     FactStatus.all [abuse, f.exploitationCausedUnfairness,
       f.manifestlyUnfairAtFormation, f.juristicActPerformed]⟩

theorem art151_unfairness_exact (f : UnfairnessFacts) :
    art151Unfairness.expected f =
      FactStatus.all [f.exploitsDistress.or f.exploitsLackOfJudgment,
        f.exploitationCausedUnfairness, f.manifestlyUnfairAtFormation,
        f.juristicActPerformed] := rfl

theorem art151_unfairness_iff (f : UnfairnessFacts) :
    art151Unfairness.expected f = .established ↔
      (f.exploitsDistress = .established ∨
        f.exploitsLackOfJudgment = .established) ∧
      f.exploitationCausedUnfairness = .established ∧
      f.manifestlyUnfairAtFormation = .established ∧
      f.juristicActPerformed = .established := by
  unfold art151Unfairness
  rw [FactStatus.all_eq_established_iff]
  simp only [either_iff, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq]

theorem art151_unfairness_negated_iff (f : UnfairnessFacts) :
    art151Unfairness.expected f = .negated ↔
      (f.exploitsDistress = .negated ∧
        f.exploitsLackOfJudgment = .negated) ∨
      f.exploitationCausedUnfairness = .negated ∨
      f.manifestlyUnfairAtFormation = .negated ∨
      f.juristicActPerformed = .negated := by
  simp [art151Unfairness, all4_negated_iff, FactStatus.or_eq_negated_iff]

/-- 保持其余事实相同，仅改变因果关系：成立、否定、未定三组对照。 -/
theorem art151_causation_edges :
    art151Unfairness.expected
      ⟨.established, .negated, .established, .established, .established⟩ = .established ∧
    art151Unfairness.expected
      ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art151Unfairness.expected
      ⟨.established, .negated, .undetermined, .established, .established⟩ = .undetermined := by
  decide

theorem art151_unfairness_edges :
    art151Unfairness.expected ⟨.established, .negated, .established, .established, .established⟩ = .established ∧
    art151Unfairness.expected ⟨.negated, .established, .established, .established, .established⟩ = .established ∧
    art151Unfairness.expected ⟨.negated, .negated, .established, .established, .established⟩ = .negated ∧
    art151Unfairness.expected ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art151Unfairness.expected ⟨.established, .negated, .established, .negated, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号与主要辅助来源，防止条文错位。
example :
    [(art147Mistake.reading.source.provision.article.base,
        art147Mistake.reading.source.provision.paragraph),
      (art148PartyFraud.reading.source.provision.article.base,
        art148PartyFraud.reading.source.provision.paragraph),
      (art151Unfairness.reading.source.provision.article.base,
        art151Unfairness.reading.source.provision.paragraph)].map (fun p => (p.1, p.2)) =
      [(147, "1"), (148, "1"), (151, "1")] := rfl

example :
    [art147Mistake.reading, art148PartyFraud.reading, art151Unfairness.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[], [], [(151, "1")]] := rfl

end CnLaw.Semantics.CivilCommercial.VoidableGrounds

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第六十七条第一款、第六十八条：自首与立功的成立边界

2023 年修正、2024-03-01 施行的现行《中华人民共和国刑法》总则文本
（`cn_08_001`，`corpus/criminal_law_general.md`）第六十七条第一款与第六十八条；
并对照最高人民法院《关于处理自首和立功具体应用法律若干问题的解释》
（法释〔1998〕8号，1998-05-09 施行）与《关于处理自首和立功若干具体问题的意见》
（法发〔2010〕60号，2010-12-22 印发）中与本专题直接对应的认定规则。

本模块只正面建模以下边界：
- 第六十七条第一款一般自首的“自动投案 + 如实供述自己的罪行”两项成立要件，
  以及“可以从轻或者减轻处罚；犯罪较轻的可以免除处罚”的许可范围；
- 自动投案在形迹可疑盘问、亲友送案/亲友带领抓捕等路径上的区分；
- 如实供述主要犯罪事实、身份情况差别、翻供后一审判决前恢复供述、
  共同犯罪中供述所知同案犯等认定；
- 第六十八条一般立功、重大立功、立功线索来源排除、协助抓捕认定，
  以及一般立功与重大立功的从宽许可范围。

未建模：第六十七条第二、三款准自首与坦白（既有
`CnLaw.Semantics.OtherOffenceDisclosure` 已单独处理）；第六十八条以降的
减刑、假释实体裁量；职务犯罪案件特别意见（法发〔2009〕13号）；
立功线索查证程序、证据材料审查、共同犯罪量刑平衡及个案裁量幅度。
本模块不认定立法缺陷；所有外部事实均保留为 `.undetermined` 或由调用者核定。
-/

namespace CnLaw.Semantics.CriminalSurrenderAndMerit

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值析取否定的通用展开"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 一、第六十七条第一款：一般自首的成立与从宽许可 -/

@[legal_model] structure SurrenderFacts where
  /-- 是否属于第六十七条第一款意义上的自动投案。 -/
  autoSurrender : FactStatus
  /-- 是否如实供述自己的罪行。 -/
  truthfulOwnCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67p1Surrender : LegalModel (SurrenderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 67 "1"
       "犯罪以后自动投案，如实供述自己的罪行的，是自首。对于自首的犯罪分子，可以从轻或者减轻处罚。其中，犯罪较轻的，可以免除处罚。"
     methods := [.literal]
     conclusion := "自动投案与如实供述自己的罪行两项同时成立，才成立第六十七条第一款的自首；任一要件不成立，即不成立该款自首。"
     scopeNote := "仅核第六十七条第一款一般自首；第二、三款准自首与坦白另见既有专题 CnLaw.Semantics.OtherOffenceDisclosure。"
     supporting := [
       ⟨⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
           "1998-05-09", 1, "1"⟩,
         "根据刑法第六十七条第一款的规定，犯罪以后自动投案，如实供述自己的罪行的，是自首。"⟩,
         .authoritativeInterpretation, "1998 年解释第一条重申第六十七条第一款的两项成立要件。"⟩]
     externalFacts := ["是否自动投案、是否如实供述自己的罪行，均须由办案机关依法认定。"] },
   fun f => f.autoSurrender.and f.truthfulOwnCrime⟩

theorem art67p1_surrender_iff (f : SurrenderFacts) :
    art67p1Surrender.expected f = .established ↔
      f.autoSurrender = .established ∧ f.truthfulOwnCrime = .established := by
  simp [art67p1Surrender, FactStatus.and_eq_established_iff]

theorem art67p1_missing_auto_surrender :
    art67p1Surrender.expected ⟨.negated, .established⟩ = .negated := by
  decide

theorem art67p1_unknown_truthful :
    art67p1Surrender.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

/-- 第六十七条第一款从宽许可：自首成立即许可从轻或者减轻；犯罪较轻另许可免除。
`FactStatus` 表示该款对这一从宽选择的许可是否成立，而不是法院必须作出该选择。 -/
@[legal_model] def art67p1Leniency :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 67 "1"
       "对于自首的犯罪分子，可以从轻或者减轻处罚。其中，犯罪较轻的，可以免除处罚。"
     methods := [.literal]
     conclusion := "自首成立时，可以从轻或者减轻处罚；犯罪较轻时，可以免除处罚。三项均为“可以”的许可，不要求法院必须选择某一项。"
     scopeNote := "仅核第六十七条第一款的从宽许可范围；犯罪较轻的实体标准、具体从宽幅度与其他法定、酌定量刑情节由外部判断。"
     supporting := [
       ⟨⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
           "1998-05-09", 1, "3"⟩,
         "根据刑法第六十七条第一款的规定，对于自首的犯罪分子，可以从轻或者减轻处罚；对于犯罪较轻的，可以免除处罚。"⟩,
         .authoritativeInterpretation, "1998 年解释第三条复述自首的法定从宽许可。"⟩,
       ⟨⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
           "2010-12-22", 8, "八"⟩,
         "具有自首或者立功情节的，一般应依法从轻、减轻处罚；犯罪情节较轻的，可以免除处罚。"⟩,
         .authoritativeInterpretation, "2010 年意见第八部分提出从宽处罚的一般把握；其“一般应”表述不改变刑法“可以”的法定许可范围。"⟩]
     assumptions := ["以 FactStatus 记录三项许可是否成立；不将“可以”解释为必须从宽。"]
     externalFacts := ["犯罪是否属于“犯罪较轻”、是否具有其他从重或从宽情节、最终从宽幅度。"] },
   fun surrender crimeMinor =>
     (surrender, surrender, surrender.and crimeMinor)⟩

theorem art67p1_leniency_iff (s c : FactStatus) :
    ((art67p1Leniency.expected s c).1 = .established ↔ s = .established) ∧
    ((art67p1Leniency.expected s c).2.1 = .established ↔ s = .established) ∧
    ((art67p1Leniency.expected s c).2.2 = .established ↔
      s = .established ∧ c = .established) := by
  cases s <;> cases c <;> simp [art67p1Leniency, FactStatus.and_eq_established_iff]

/-- 自首成立但“犯罪较轻”未定时，从轻或减轻许可已经成立，免除许可仍未定。 -/
theorem art67p1_leniency_missing_minor :
    (art67p1Leniency.expected .established .undetermined).1 = .established ∧
    (art67p1Leniency.expected .established .undetermined).2.1 = .established ∧
    (art67p1Leniency.expected .established .undetermined).2.2 = .undetermined := by
  decide

/-- 自首不成立时，本款不再产生从宽许可。 -/
theorem art67p1_no_surrender_no_leniency (c : FactStatus) :
    (art67p1Leniency.expected .negated c).1 = .negated ∧
    (art67p1Leniency.expected .negated c).2.1 = .negated ∧
    (art67p1Leniency.expected .negated c).2.2 = .negated := by
  cases c <;> decide

/-! ## 二、自动投案的具体边界 -/

/-- 2010 年意见第一部分：仅因形迹可疑被盘问、教育后主动交代的，
视为自动投案；但发现与犯罪有关物品的，不能认定自动投案。 -/
@[legal_model] structure SuspiciousFacts where
  questionedAsSuspicious : FactStatus
  confessed : FactStatus
  incriminatingItemsFound : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67SuspiciousRoute :
    LegalModel (SuspiciousFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
         "2010-12-22", 1, "一"⟩,
       "罪行未被有关部门、司法机关发觉，仅因形迹可疑被盘问、教育后，主动交代了犯罪事实的，应当视为自动投案，但有关部门、司法机关在其身上、随身携带的物品、驾乘的交通工具等处发现与犯罪有关的物品的，不能认定为自动投案。"⟩
     methods := [.literal]
     conclusion := "仅因形迹可疑被盘问、教育后主动交代犯罪事实，且未发现与犯罪有关物品的，视为自动投案；发现与犯罪有关物品的，该路径不能认定为自动投案。"
     scopeNote := "仅核 2010 年意见第一部分“形迹可疑被盘问”这一视为自动投案的路径；不排除其他自动投案路径。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 67 "1"
         "犯罪以后自动投案，如实供述自己的罪行的，是自首。",
         .relatedProvision, "第六十七条第一款为自动投案提供上位法依据；具体视为情形由 2010 年意见细化。"⟩]
     externalFacts := ["是否处于罪行未被发觉、仅因形迹可疑被盘问教育的场景，是否主动交代，是否发现与犯罪有关物品。"] },
   fun f => FactStatus.all [f.questionedAsSuspicious, f.confessed, f.incriminatingItemsFound.not]⟩

theorem art67_suspicious_route_iff (f : SuspiciousFacts) :
    art67SuspiciousRoute.expected f = .established ↔
      f.questionedAsSuspicious = .established ∧ f.confessed = .established ∧
        f.incriminatingItemsFound = .negated := by
  simp [art67SuspiciousRoute, FactStatus.all_eq_established_iff, not_established_iff]

/-- 一旦发现与犯罪有关物品，该形迹可疑路径即不能认定为自动投案。 -/
theorem art67_suspicious_items_defeat (q c : FactStatus) :
    art67SuspiciousRoute.expected ⟨q, c, .established⟩ = .negated := by
  cases q <;> cases c <;> decide

/-- 2010 年意见第一部分与 1998 年解释第一条第一款：亲友送案、规劝陪同与
亲友带领抓捕的路径区分，分别记录自动投案路径与可参照自首酌情从轻。 -/
@[legal_model] structure RelativeSurrenderFacts where
  /-- 1998 年解释第一条第一款：经亲友规劝、陪同投案，或亲友报案/通知后送去投案。 -/
  persuadedAccompaniedOrReported : FactStatus
  /-- 2010 年意见第一部分：亲友采用捆绑等手段送到司法机关。 -/
  boundDelivery : FactStatus
  /-- 2010 年意见第一部分：亲友带领侦查人员前来抓捕时无拒捕行为。 -/
  ledArrestWithoutResistance : FactStatus
  /-- 是否如实供认犯罪事实。 -/
  confessedTruthfully : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67RelativeSurrender :
    LegalModel (RelativeSurrenderFacts →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
         "2010-12-22", 1, "一"⟩,
       "犯罪嫌疑人被亲友采用捆绑等手段送到司法机关，或者在亲友带领侦查人员前来抓捕时无拒捕行为，并如实供认犯罪事实的，虽然不能认定为自动投案，但可以参照法律对自首的有关规定酌情从轻处罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "亲友采用捆绑等手段送案，或亲友带领侦查人员抓捕时无拒捕并如实供认的，不能认定为自动投案，但可参照自首的有关规定酌情从轻；1998 年解释第一条第一款规定的经亲友规劝、陪同投案或亲友报案/通知后送去投案，则应视为自动投案。"
     scopeNote := "仅比较亲友送案、陪同投案与亲友带领抓捕三类路径；三类事实可能交叉时由外部核定，冲突输入不自动择一。"
     supporting := [
       ⟨⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
           "1998-05-09", 1, "1.1"⟩,
         "并非出于犯罪嫌疑人主动，而是经亲友规劝、陪同投案的；公安机关通知犯罪嫌疑人的亲友，或者亲友主动报案后，将犯罪嫌疑人送去投案的，也应当视为自动投案。"⟩,
         .authoritativeInterpretation, "1998 年解释第一条第一款将亲友规劝、陪同及报案/通知后送去投案列为视为自动投案。"⟩]
     assumptions := ["三项路径事实由办案机关分别核定；本模型按强三值逻辑并列其法律效果，不把冲突事实强行归一。"],
     externalFacts := ["行为人是否经亲友规劝、陪同或由亲友报案后送去投案，是否被捆绑送案，亲友是否带领侦查人员抓捕，是否无拒捕并如实供认。"] },
   fun f =>
     (f.persuadedAccompaniedOrReported,
      f.boundDelivery.or f.ledArrestWithoutResistance,
      (f.boundDelivery.or f.ledArrestWithoutResistance).and f.confessedTruthfully)⟩

theorem art67_relative_routes_iff (f : RelativeSurrenderFacts) :
    ((art67RelativeSurrender.expected f).1 = .established ↔
        f.persuadedAccompaniedOrReported = .established) ∧
    ((art67RelativeSurrender.expected f).2.1 = .established ↔
        f.boundDelivery = .established ∨ f.ledArrestWithoutResistance = .established) ∧
    ((art67RelativeSurrender.expected f).2.2 = .established ↔
        (f.boundDelivery = .established ∨ f.ledArrestWithoutResistance = .established) ∧
        f.confessedTruthfully = .established) := by
  simp [art67RelativeSurrender, either_iff, FactStatus.and_eq_established_iff]

/-- 仅被捆绑送案而未经规劝、陪同投案时，不成立视为自动投案路径，
但如如实供认，仍属于可参照自首酌情从轻的情形。 -/
theorem art67_relative_bound_delivery (c : FactStatus) :
    (art67RelativeSurrender.expected
      ⟨.negated, .established, .negated, c⟩).1 = .negated ∧
    (art67RelativeSurrender.expected
      ⟨.negated, .established, .negated, c⟩).2.1 = .established ∧
    (art67RelativeSurrender.expected
      ⟨.negated, .established, .negated, .established⟩).2.2 = .established := by
  cases c <;> decide

/-- 如实供述自己的罪行须交代主要犯罪事实；多次实施同种罪行时，
已交代情节重于或数额多于未交代的，一般认定为主要犯罪事实；
无法区分或数额相当的一般不认定；在司法机关掌握主要犯罪事实前主动交代的，认定。 -/
@[legal_model] structure TruthfulMainFacts where
  /-- 已交代的犯罪数额或危害权重。 -/
  confessedWeight : Nat
  /-- 未交代的犯罪数额或危害权重。 -/
  unconfessedWeight : Nat
  /-- 无法用数值比较时，已交代的犯罪情节是否重于未交代。 -/
  qualitativelyHeavier : FactStatus
  /-- 是否在司法机关掌握主要犯罪事实之前主动交代。 -/
  disclosedBeforeAuthoritiesMastered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67MainFacts :
    LegalModel (TruthfulMainFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
         "2010-12-22", 2, "二"⟩,
       "虽然投案后没有交代全部犯罪事实，但如实交代的犯罪情节重于未交代的犯罪情节，或者如实交代的犯罪数额多于未交代的犯罪数额，一般应认定为如实供述自己的主要犯罪事实。无法区分已交代的与未交代的犯罪情节的严重程度，或者已交代的犯罪数额与未交代的犯罪数额相当，一般不认定为如实供述自己的主要犯罪事实。"⟩
     methods := [.literal, .systematic]
     conclusion := "已交代的犯罪情节重于未交代、或已交代的犯罪数额多于未交代的，一般认定为如实供述主要犯罪事实；无法区分或数额相当的一般不认定；投案时未交代主要事实但在司法机关掌握主要事实之前主动交代的，仍认定为如实供述。"
     scopeNote := "以抽象非负整数权重代表已核对、可比较的犯罪情节或数额；权重相等或未超过时按“一般”规则处理，具体例外由法学复核判断。"
     supporting := [
       ⟨⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
           "2010-12-22", 2, "二"⟩,
         "犯罪嫌疑人自动投案时虽然没有交代自己的主要犯罪事实，但在司法机关掌握其主要犯罪事实之前主动交代的，应认定为如实供述自己的罪行。"⟩,
         .authoritativeInterpretation, "2010 年意见第二部分后段关于主动交代时点的规定。"⟩,
       ⟨⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
           "1998-05-09", 1, "1.2"⟩,
         "如实供述自己的罪行，是指犯罪嫌疑人自动投案后，如实交代自己的主要犯罪事实。"⟩,
         .authoritativeInterpretation, "1998 年解释第一条第二款将如实供述限定为主要犯罪事实。"⟩]
     assumptions := ["confessedWeight、unconfessedWeight 为同一计量尺度下的非负整数权重，不设具体罪名换算。"],
     externalFacts := ["情节是否重于、数额是否多于、是否在司法机关掌握主要犯罪事实之前主动交代。"] },
   fun f =>
     let weightOk := FactStatus.ofBool (decide (f.unconfessedWeight < f.confessedWeight))
     weightOk.or (f.qualitativelyHeavier.or f.disclosedBeforeAuthoritiesMastered)⟩

theorem art67_main_facts_iff (f : TruthfulMainFacts) :
    art67MainFacts.expected f = .established ↔
      f.unconfessedWeight < f.confessedWeight ∨
        f.qualitativelyHeavier = .established ∨
        f.disclosedBeforeAuthoritiesMastered = .established := by
  unfold art67MainFacts
  simp only [FactStatus.ofBool, either_iff]
  cases f.qualitativelyHeavier <;> cases f.disclosedBeforeAuthoritiesMastered <;>
    by_cases h : f.unconfessedWeight < f.confessedWeight <;> simp [h]

theorem art67_main_facts_edges :
    art67MainFacts.expected ⟨10, 9, .negated, .negated⟩ = .established ∧
    art67MainFacts.expected ⟨10, 10, .negated, .negated⟩ = .negated ∧
    art67MainFacts.expected ⟨0, 0, .negated, .established⟩ = .established ∧
    art67MainFacts.expected ⟨9, 10, .established, .negated⟩ = .established := by
  decide

/-- 供述身份等情况与真实情况有差别，但不影响定罪量刑的，
仍认定为如实供述；自动投案后隐瞒真实身份等情况，影响定罪量刑的，不认定。 -/
@[legal_model] structure IdentityMismatchFacts where
  identityMismatch : FactStatus
  affectsConvictionOrSentencing : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67IdentityTruthful :
    LegalModel (IdentityMismatchFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
         "2010-12-22", 2, "二"⟩,
       "犯罪嫌疑人供述的身份等情况与真实情况虽有差别，但不影响定罪量刑的，应认定为如实供述自己的罪行。犯罪嫌疑人自动投案后隐瞒自己的真实身份等情况，影响对其定罪量刑的，不能认定为如实供述自己的罪行。"⟩
     methods := [.literal]
     conclusion := "身份等情况与真实情况有差别但不影响定罪量刑的，不影响如实供述认定；自动投案后隐瞒真实身份等情况且影响定罪量刑的，不能认定为如实供述。"
     scopeNote := "只判断身份、年龄、职业、住址、前科等情况对如实供述认定的影响；是否影响定罪量刑须由办案机关核定。"
     externalFacts := ["是否存在身份等情况差别或隐瞒，以及是否影响定罪量刑。"] },
   fun f => (f.identityMismatch.and f.affectsConvictionOrSentencing).not⟩

theorem art67_identity_truthful_iff (f : IdentityMismatchFacts) :
    art67IdentityTruthful.expected f = .established ↔
      f.identityMismatch = .negated ∨
        f.affectsConvictionOrSentencing = .negated := by
  simp only [art67IdentityTruthful, not_established_iff, and_negated_iff]

/-- 自动投案并如实供述后又翻供的，原则上不能认定为自首；
但在一审判决前又能如实供述的，应当认定为自首。 -/
@[legal_model] structure RecantFacts where
  /-- 原已具备自动投案并如实供述自己的罪行。 -/
  originalSurrender : FactStatus
  /-- 自动投案并如实供述后又翻供。 -/
  recanted : FactStatus
  /-- 在一审判决前又能如实供述。 -/
  restoredBeforeFirstInstance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67Recantation :
    LegalModel (RecantFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
         "1998-05-09", 1, "1.2"⟩,
       "犯罪嫌疑人自动投案并如实供述自己的罪行后又翻供的，不能认定为自首；但在一审判决前又能如实供述的，应当认定为自首。"⟩
     methods := [.literal]
     conclusion := "翻供原则否定自首，但一审判决前恢复如实供述的，自首成立；未翻供时，原已具备的自首不受影响。"
     scopeNote := "只核翻供与恢复供述的时点均在本题事实内；一审判决后的恢复、翻供原因及与其他情节的叠加另核。"
     externalFacts := ["是否在原自首后翻供，是否在一审判决前恢复如实供述。"] },
   fun f => f.originalSurrender.and (f.recanted.not.or f.restoredBeforeFirstInstance)⟩

theorem art67_recantation_iff (f : RecantFacts) :
    art67Recantation.expected f = .established ↔
      f.originalSurrender = .established ∧
        (f.recanted = .negated ∨ f.restoredBeforeFirstInstance = .established) := by
  simp [art67Recantation, FactStatus.and_eq_established_iff, either_iff, not_established_iff]

theorem art67_recantation_edges :
    art67Recantation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art67Recantation.expected ⟨.established, .established, .established⟩ = .established ∧
    art67Recantation.expected ⟨.established, .negated, .negated⟩ = .established := by
  decide

/-- 共同犯罪案件中，除如实供述自己的罪行，还应当供述所知的同案犯；
主犯则应当供述所知其他同案犯的共同犯罪事实，才能认定为自首。 -/
@[legal_model] structure JointOffenderFacts where
  ownCrime : FactStatus
  knownCoOffenders : FactStatus
  principal : FactStatus
  jointFactsOfOthers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67JointOffender :
    LegalModel (JointOffenderFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
         "1998-05-09", 1, "1.2"⟩,
       "共同犯罪案件中的犯罪嫌疑人，除如实供述自己的罪行，还应当供述所知的同案犯，主犯则应当供述所知其他同案犯的共同犯罪事实，才能认定为自首。"⟩
     methods := [.literal]
     conclusion := "共同犯罪人须如实供述自己的罪行并供述所知的同案犯；主犯还须供述所知其他同案犯的共同犯罪事实，才成立自首。"
     scopeNote := "只核共同犯罪中自首的供述范围；同案犯身份、是否主犯及所知范围须由办案机关核定。"
     externalFacts := ["是否如实供述本人罪行、是否供述所知同案犯、是否主犯、是否供述所知其他同案犯共同犯罪事实。"] },
   fun f =>
     let requirement :=
       if f.jointFactsOfOthers = .established then .established
       else
         match f.principal with
         | .established => f.jointFactsOfOthers
         | .negated => .established
         | .undetermined => .undetermined
     f.ownCrime.and (f.knownCoOffenders.and requirement)⟩

theorem art67_joint_principal_iff (f : JointOffenderFacts)
    (h : f.principal = .established) :
    art67JointOffender.expected f = .established ↔
      f.ownCrime = .established ∧ f.knownCoOffenders = .established ∧
        f.jointFactsOfOthers = .established := by
  unfold art67JointOffender
  cases hj : f.jointFactsOfOthers <;> simp [h, hj, FactStatus.and_eq_established_iff]

theorem art67_joint_nonprincipal_iff (f : JointOffenderFacts)
    (h : f.principal = .negated) :
    art67JointOffender.expected f = .established ↔
      f.ownCrime = .established ∧ f.knownCoOffenders = .established := by
  unfold art67JointOffender
  cases f.jointFactsOfOthers <;> simp [h, FactStatus.and_eq_established_iff]

theorem art67_joint_unknown_principal :
    art67JointOffender.expected
      ⟨.established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art67JointOffender.expected
      ⟨.established, .established, .undetermined, .established⟩ = .established := by
  decide

/-! ## 三、第六十八条：一般立功、重大立功与线索来源排除 -/

@[legal_model] structure MeritFacts where
  exposedOtherCrimeVerified : FactStatus
  importantClueSolved : FactStatus
  preventedCrime : FactStatus
  assistedArrest : FactStatus
  otherOutstanding : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68Merit : LegalModel (MeritFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 68 "1"
       "犯罪分子有揭发他人犯罪行为，查证属实的，或者提供重要线索，从而得以侦破其他案件等立功表现的，可以从轻或者减轻处罚；有重大立功表现的，可以减轻或者免除处罚。"
     methods := [.literal]
     conclusion := "揭发他人犯罪行为经查证属实、提供重要线索得以侦破其他案件，或者 1998 年解释第五条列明的阻止他人犯罪、协助抓捕、其他突出表现，任一成立即认定有立功表现。"
     scopeNote := "限于第六十八条与 1998 年解释第五条所列立功表现；第六十八条“等立功表现”的其余开放情形及立功线索查证程序另核。"
     supporting := [
       ⟨⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
           "1998-05-09", 5, "5"⟩,
         "犯罪分子到案后有检举、揭发他人犯罪行为，包括共同犯罪案件中的犯罪分子揭发同案犯共同犯罪以外的其他犯罪，经查证属实；提供侦破其他案件的重要线索，经查证属实；阻止他人犯罪活动；协助司法机关抓捕其他犯罪嫌疑人（包括同案犯）；具有其他有利于国家和社会的突出表现的，应当认定为有立功表现。"⟩,
         .authoritativeInterpretation, "1998 年解释第五条列举五类立功表现；共同犯罪人揭发同案犯共同犯罪以外的其他犯罪属于立功，共同犯罪事实本体的揭发另见第六条。"⟩]
     externalFacts := ["各项行为是否成立、是否查证属实、是否侦破其他案件或抓获其他犯罪嫌疑人。"] },
   fun f =>
     f.exposedOtherCrimeVerified.or
       (f.importantClueSolved.or
         (f.preventedCrime.or (f.assistedArrest.or f.otherOutstanding)))⟩

theorem art68_merit_iff (f : MeritFacts) :
    art68Merit.expected f = .established ↔
      f.exposedOtherCrimeVerified = .established ∨
      f.importantClueSolved = .established ∨
      f.preventedCrime = .established ∨
      f.assistedArrest = .established ∨
      f.otherOutstanding = .established := by
  simp [art68Merit, either_iff]

theorem art68_merit_edges :
    art68Merit.expected ⟨.negated, .negated, .negated, .negated, .established⟩ = .established := by
  decide

/-- 重大立功：1998 年解释第七条第一款前四项案件类重大表现适用第二款案件标准；
第五项“对国家和社会有其他重大贡献”不套用该案件标准。 -/
@[legal_model] structure MajorMeritFacts where
  /-- 检举揭发重大犯罪、提供侦破重大案件重要线索、阻止重大犯罪、
  协助抓捕重大犯罪嫌疑人等案件类重大表现之一。 -/
  majorCaseConduct : FactStatus
  possibleLifeOrAbove : FactStatus
  significantInfluence : FactStatus
  /-- 案件类重大标准的“等情形”外部输入。 -/
  otherMajorStandard : FactStatus
  /-- 对国家和社会有其他重大贡献等非案件类重大表现。 -/
  otherMajorContribution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68MajorMerit :
    LegalModel (MajorMeritFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 68 "1"
       "有重大立功表现的，可以减轻或者免除处罚。"
     methods := [.literal, .systematic]
     conclusion := "检举揭发重大犯罪、提供侦破重大案件重要线索、阻止重大犯罪、协助抓捕重大犯罪嫌疑人等案件类重大表现，须符合可能判处无期徒刑以上刑罚、案件在本省或全国有较大影响等案件标准之一；对国家和社会有其他重大贡献等非案件类表现，不要求套用案件标准，单独成立即可认定重大立功。"
     scopeNote := "按 1998 年解释第七条区分案件类与非案件类重大表现：第二款案件标准只约束前四项“重大犯罪、重大案件、重大犯罪嫌疑人”；第五项其他重大贡献独立判断，不把案件标准额外加给其他重大贡献；案件标准的“等情形”保留为 otherMajorStandard 外部输入。"
     supporting := [
       ⟨⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
           "1998-05-09", 7, "7"⟩,
         "犯罪分子有检举、揭发他人重大犯罪行为，经查证属实；提供侦破其他重大案件的重要线索，经查证属实；阻止他人重大犯罪活动；协助司法机关抓捕其他重大犯罪嫌疑人（包括同案犯）；对国家和社会有其他重大贡献等表现的，应当认定为有重大立功表现。"⟩,
         .authoritativeInterpretation, "1998 年解释第七条列举重大立功表现。"⟩,
       ⟨⟨⟨.pending "spc-1998-8" "最高人民法院关于处理自首和立功具体应用法律若干问题的解释",
           "1998-05-09", 7, "7.2"⟩,
         "前款所称“重大犯罪”、“重大案件”、“重大犯罪嫌疑人”的标准，一般是指犯罪嫌疑人、被告人可能被判处无期徒刑以上刑罚或者案件在本省、自治区、直辖市或者全国范围内有较大影响等情形。"⟩,
         .authoritativeInterpretation, "1998 年解释第七条第二款规定“重大”的一般标准只适用于前款所列重大犯罪、重大案件、重大犯罪嫌疑人。"⟩]
     externalFacts := ["是否具有案件类重大表现，是否可能判处无期徒刑以上刑罚，案件是否有较大影响，案件标准是否属于其他重大情形，是否对国家和社会有其他重大贡献。"] },
   fun f =>
     let caseStandard :=
       f.possibleLifeOrAbove.or (f.significantInfluence.or f.otherMajorStandard)
     let caseMajor := f.majorCaseConduct.and caseStandard
     caseMajor.or f.otherMajorContribution⟩

theorem art68_major_merit_exact (f : MajorMeritFacts) :
    art68MajorMerit.expected f =
      (f.majorCaseConduct.and
        (f.possibleLifeOrAbove.or
          (f.significantInfluence.or f.otherMajorStandard))).or
        f.otherMajorContribution := rfl

theorem art68_major_merit_iff (f : MajorMeritFacts) :
    art68MajorMerit.expected f = .established ↔
      (f.majorCaseConduct = .established ∧
        (f.possibleLifeOrAbove = .established ∨
          f.significantInfluence = .established ∨
          f.otherMajorStandard = .established)) ∨
      f.otherMajorContribution = .established := by
  simp [art68MajorMerit, FactStatus.and_eq_established_iff, either_iff]

theorem art68_major_merit_negated_iff (f : MajorMeritFacts) :
    art68MajorMerit.expected f = .negated ↔
      f.otherMajorContribution = .negated ∧
        (f.majorCaseConduct = .negated ∨
          (f.possibleLifeOrAbove = .negated ∧
            f.significantInfluence = .negated ∧
            f.otherMajorStandard = .negated)) := by
  simp [art68MajorMerit, and_negated_iff, or_negated_iff]
  constructor <;> intro h <;> exact ⟨h.2, h.1⟩

theorem art68_major_merit_edges :
    art68MajorMerit.expected
      ⟨.established, .established, .negated, .negated, .negated⟩ = .established ∧
    art68MajorMerit.expected
      ⟨.established, .negated, .established, .negated, .negated⟩ = .established ∧
    art68MajorMerit.expected
      ⟨.established, .negated, .negated, .established, .negated⟩ = .established ∧
    art68MajorMerit.expected
      ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art68MajorMerit.expected
      ⟨.negated, .established, .negated, .negated, .negated⟩ = .negated ∧
    art68MajorMerit.expected
      ⟨.negated, .negated, .negated, .negated, .established⟩ = .established := by
  decide

/-- 非案件类其他重大贡献独立成立；案件标准全否不影响其认定。 -/
theorem art68_other_major_contribution_independent :
    art68MajorMerit.expected
      ⟨.negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art68MajorMerit.expected
      ⟨.established, .negated, .negated, .negated, .established⟩ = .established := by
  decide

/-- 2010 年意见第四部分：通过非法手段、违反监管规定、职务获取或亲友提供的
他人犯罪线索，不能认定为有立功表现。 -/
@[legal_model] structure MeritSourceFacts where
  /-- 贿买、暴力、胁迫等非法手段，或被羁押后与律师、亲友会见过程中违反监管规定获取线索。 -/
  illegalMeansOrViolation : FactStatus
  /-- 本人以往查办犯罪职务活动中掌握，或从负有查办犯罪、监管职责的国家工作人员处获取线索。 -/
  dutyObtained : FactStatus
  /-- 亲友为使犯罪分子立功，向司法机关提供他人犯罪线索、协助抓捕。 -/
  relativeProvided : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68MeritSourceValid :
    LegalModel (MeritSourceFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
         "2010-12-22", 4, "四"⟩,
       "犯罪分子通过贿买、暴力、胁迫等非法手段，或者被羁押后与律师、亲友会见过程中违反监管规定，获取他人犯罪线索并“检举揭发”的，不能认定为有立功表现。"⟩
     methods := [.literal]
     conclusion := "立功线索来源存在非法手段、违反监管规定、职务获取或亲友提供之一的，不能认定为有立功表现；三类排除情形均不成立时，来源合规。"
     scopeNote := "仅核 2010 年意见第四部分所列来源排除；2009 年职务犯罪特别意见等其他规范与个案证据审查另核。"
     supporting := [
       ⟨⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
           "2010-12-22", 4, "四"⟩,
         "犯罪分子将本人以往查办犯罪职务活动中掌握的，或者从负有查办犯罪、监管职责的国家工作人员处获取的他人犯罪线索予以检举揭发的，不能认定为有立功表现。"⟩,
         .authoritativeInterpretation, "2010 年意见第四部分第二段的职务来源排除。"⟩,
       ⟨⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
           "2010-12-22", 4, "四"⟩,
         "犯罪分子亲友为使犯罪分子“立功”，向司法机关提供他人犯罪线索、协助抓捕犯罪嫌疑人的，不能认定为犯罪分子有立功表现。"⟩,
         .authoritativeInterpretation, "2010 年意见第四部分第三段的亲友提供排除。"⟩]
     externalFacts := ["立功线索来源是否属于非法手段、违反监管规定、职务获取或亲友提供。"] },
   fun f =>
     FactStatus.all
       [f.illegalMeansOrViolation.not, f.dutyObtained.not, f.relativeProvided.not]⟩

theorem art68_merit_source_valid_iff (f : MeritSourceFacts) :
    art68MeritSourceValid.expected f = .established ↔
      f.illegalMeansOrViolation = .negated ∧
        f.dutyObtained = .negated ∧ f.relativeProvided = .negated := by
  simp [art68MeritSourceValid, FactStatus.all_eq_established_iff, not_established_iff]

theorem art68_merit_source_exclusion :
    art68MeritSourceValid.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art68MeritSourceValid.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art68MeritSourceValid.expected ⟨.negated, .negated, .established⟩ = .negated := by
  decide

/-- 2010 年意见第五部分：按安排约至指定地点、当场指认辨认、带领侦查人员抓获、
提供司法机关尚未掌握的其他案件犯罪嫌疑人联络方式或藏匿地址等行为，
并使司法机关抓获其他犯罪嫌疑人的，属于协助抓捕；仅提供同案犯基本情况或
犯罪前、犯罪中掌握的同案犯联络方式、藏匿地址的，不能认定为协助抓捕。 -/
@[legal_model] structure AssistArrestFacts where
  arrangedLure : FactStatus
  identifiedInPerson : FactStatus
  ledArrest : FactStatus
  providedUnknownContactOrHideout : FactStatus
  causedArrest : FactStatus
  /-- 仅提供同案犯姓名、住址、体貌特征等基本情况，或犯罪前、犯罪中掌握、使用的
  同案犯联络方式、藏匿地址，且无前述协助行为。 -/
  basicInfoOnly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68AssistArrest :
    LegalModel (AssistArrestFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
         "2010-12-22", 5, "五"⟩,
       "犯罪分子具有下列行为之一，使司法机关抓获其他犯罪嫌疑人的，属于《解释》第五条规定的“协助司法机关抓捕其他犯罪嫌疑人”：1、按照司法机关的安排，以打电话、发信息等方式将其他犯罪嫌疑人（包括同案犯）约至指定地点的；2、按照司法机关的安排，当场指认、辨认其他犯罪嫌疑人（包括同案犯）的；3、带领侦查人员抓获其他犯罪嫌疑人（包括同案犯）的；4、提供司法机关尚未掌握的其他案件犯罪嫌疑人的联络方式、藏匿地址的，等等。"⟩
     methods := [.literal]
     conclusion := "具有 2010 年意见第五部分列明行为之一并使司法机关抓获其他犯罪嫌疑人，且不属于仅提供基本情况或犯罪前、犯罪中掌握的同案犯联络方式、藏匿地址的，属于协助抓捕。"
     scopeNote := "仅核 2010 年意见第五部分所列行为类型及“使司法机关抓获”这一结果要件；清单末尾“等等”所指其他协助行为另核。"
     supporting := [
       ⟨⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
           "2010-12-22", 5, "五"⟩,
         "犯罪分子提供同案犯姓名、住址、体貌特征等基本情况，或者提供犯罪前、犯罪中掌握、使用的同案犯联络方式、藏匿地址，司法机关据此抓捕同案犯的，不能认定为协助司法机关抓捕同案犯。"⟩,
         .authoritativeInterpretation, "2010 年意见第五部分第二款明确基本情况及犯罪前、犯罪中掌握信息不能认定为协助抓捕。"⟩]
     externalFacts := ["是否实施所列四类行为之一，是否因此使司法机关抓获其他犯罪嫌疑人，是否属于仅提供基本情况或犯罪前、犯罪中掌握的信息。"] },
   fun f =>
     let qualifying :=
       f.arrangedLure.or
         (f.identifiedInPerson.or
           (f.ledArrest.or f.providedUnknownContactOrHideout))
     (qualifying.and f.causedArrest).and f.basicInfoOnly.not⟩

theorem art68_assist_arrest_iff (f : AssistArrestFacts) :
    art68AssistArrest.expected f = .established ↔
      ((f.arrangedLure = .established ∨
          (f.identifiedInPerson = .established ∨
            (f.ledArrest = .established ∨
              f.providedUnknownContactOrHideout = .established))) ∧
        f.causedArrest = .established) ∧ f.basicInfoOnly = .negated := by
  unfold art68AssistArrest
  simp only [FactStatus.and_eq_established_iff, either_iff, not_established_iff]

theorem art68_assist_basic_info_only :
    art68AssistArrest.expected
      ⟨.negated, .negated, .negated, .negated, .established, .established⟩ = .negated := by
  decide

theorem art68_assist_no_capture :
    art68AssistArrest.expected
      ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .negated := by
  decide

/-- 第六十八条从宽许可：一般立功可以从轻或者减轻；有重大立功表现的，
可以减轻或者免除处罚。`majorQualifier` 表示重大立功所要求的“重大”要件是否成立，
须与一般立功同时具备。 -/
@[legal_model] def art68Leniency :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 68 "1"
       "犯罪分子有揭发他人犯罪行为，查证属实的，或者提供重要线索，从而得以侦破其他案件等立功表现的，可以从轻或者减轻处罚；有重大立功表现的，可以减轻或者免除处罚。"
     methods := [.literal]
     conclusion := "一般立功成立时，可以从轻或者减轻处罚；重大立功成立时，可以减轻或者免除处罚。"
     scopeNote := "仅核第六十八条的从宽许可；2010 年意见第八部分关于从宽幅度的裁量、特殊情形可不从宽与共同犯罪量刑平衡另作法学判断。"
     supporting := [
       ⟨⟨⟨.pending "spc-2010-60" "最高人民法院关于处理自首和立功若干具体问题的意见",
           "2010-12-22", 8, "八"⟩,
         "虽然具有自首或者立功情节，但犯罪情节特别恶劣、犯罪后果特别严重、被告人主观恶性深、人身危险性大，或者在犯罪前即为规避法律、逃避处罚而准备自首、立功的，可以不从宽处罚。"⟩,
         .authoritativeInterpretation, "2010 年意见第八部分明确特定严重情形可不从宽，与刑法“可以”的裁量结构一致，但不等同于法条明文列举的不从宽条件。"⟩]
     assumptions := ["以 FactStatus 记录三项许可是否成立；不将“可以”解释为必须从宽。"]
     externalFacts := ["一般立功是否成立、重大立功是否成立及最终裁量幅度。"] },
   fun merit majorQualifier =>
     (merit, merit, merit.and majorQualifier)⟩

theorem art68_leniency_iff (m q : FactStatus) :
    ((art68Leniency.expected m q).1 = .established ↔ m = .established) ∧
    ((art68Leniency.expected m q).2.1 = .established ↔ m = .established) ∧
    ((art68Leniency.expected m q).2.2 = .established ↔
      m = .established ∧ q = .established) := by
  cases m <;> cases q <;> simp [art68Leniency, FactStatus.and_eq_established_iff]

/-- 一般立功成立但重大标准未定时，从轻、减轻许可已成立，免除许可未定。 -/
theorem art68_leniency_missing_major :
    (art68Leniency.expected .established .undetermined).1 = .established ∧
    (art68Leniency.expected .established .undetermined).2.1 = .established ∧
    (art68Leniency.expected .established .undetermined).2.2 = .undetermined := by
  decide

/-- 无一般立功时，本款不产生减轻或者免除许可。 -/
theorem art68_no_merit_no_leniency (q : FactStatus) :
    (art68Leniency.expected .negated q).1 = .negated ∧
    (art68Leniency.expected .negated q).2.1 = .negated ∧
    (art68Leniency.expected .negated q).2.2 = .negated := by
  cases q <;> decide

-- 逐模型核对全部主法源与主要辅助法源的条号、款号，防止疑义条文错位。
example :
    [(art67p1Surrender.reading.source.provision.article,
        art67p1Surrender.reading.source.provision.paragraph),
      (art67p1Leniency.reading.source.provision.article,
        art67p1Leniency.reading.source.provision.paragraph),
      (art67SuspiciousRoute.reading.source.provision.article,
        art67SuspiciousRoute.reading.source.provision.paragraph),
      (art67RelativeSurrender.reading.source.provision.article,
        art67RelativeSurrender.reading.source.provision.paragraph),
      (art67MainFacts.reading.source.provision.article,
        art67MainFacts.reading.source.provision.paragraph),
      (art67IdentityTruthful.reading.source.provision.article,
        art67IdentityTruthful.reading.source.provision.paragraph),
      (art67Recantation.reading.source.provision.article,
        art67Recantation.reading.source.provision.paragraph),
      (art67JointOffender.reading.source.provision.article,
        art67JointOffender.reading.source.provision.paragraph),
      (art68Merit.reading.source.provision.article,
        art68Merit.reading.source.provision.paragraph),
      (art68MajorMerit.reading.source.provision.article,
        art68MajorMerit.reading.source.provision.paragraph),
      (art68MeritSourceValid.reading.source.provision.article,
        art68MeritSourceValid.reading.source.provision.paragraph),
      (art68AssistArrest.reading.source.provision.article,
        art68AssistArrest.reading.source.provision.paragraph),
      (art68Leniency.reading.source.provision.article,
        art68Leniency.reading.source.provision.paragraph)].map
        (fun p => (p.1.base, p.1.extension, p.2)) =
      [(67, .plain, "1"), (67, .plain, "1"), (1, .plain, "一"), (1, .plain, "一"),
       (2, .plain, "二"), (2, .plain, "二"), (1, .plain, "1.2"), (1, .plain, "1.2"),
       (68, .plain, "1"), (68, .plain, "1"), (4, .plain, "四"), (5, .plain, "五"),
       (68, .plain, "1")] := rfl


-- 逐模型核对辅助司法解释法源的条号/部分序号，防止 supporting 引文错位。
example :
    [art67p1Surrender.reading, art67p1Leniency.reading,
      art67SuspiciousRoute.reading, art67RelativeSurrender.reading,
      art67MainFacts.reading, art67IdentityTruthful.reading,
      art67Recantation.reading, art67JointOffender.reading,
      art68Merit.reading, art68MajorMerit.reading, art68MeritSourceValid.reading,
      art68AssistArrest.reading, art68Leniency.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[(1, "1")], [(1, "3"), (8, "八")], [(67, "1")], [(1, "1.1")],
       [(2, "二"), (1, "1.2")], [], [], [], [(5, "5")],
       [(7, "7"), (7, "7.2")], [(4, "四"), (4, "四")], [(5, "五")],
       [(8, "八")]] := rfl

end CnLaw.Semantics.CriminalSurrenderAndMerit

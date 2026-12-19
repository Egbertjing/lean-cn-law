import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitutional.LegislationLaw.RulesAndSpecialNorms
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国立法法》法律适用位阶、备案审查与核心冲突证明（第98至103条、第107至116条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块建模第五章全部剩余十六条（第104至106条已由 `CompetenceReview` 与 `Conflict` 登记），并按照
反隐藏冲突铁律（`AGENTS.md` 第一条第3款）严格证明本章三项高优先级候选规范冲突与衔接缺口：
1. **第108条第1项 vs 第112条第3款撤销权限程序死锁（`art108_art112_autonomous_region_revocation_deadlock`）**：
   自治区制定的自治条例或单行条例经全国人大常委会批准后，若审查发现违背宪法和第85条第2款且制定机关
   拒绝修改废止，第112条第3款统一要求向委员长会议提出撤销议案并提请**全国人大常委会**会议审议决定；
   但第108条第1、2项将撤销“全国人大常委会批准的自治条例和单行条例”的权力专属于**全国人民代表大会**，
   否定常委会的撤销权，形成无移送出口的权限冲突与程序死锁。
2. **第110条第1至2款 vs 第113条审查反馈主体遗漏（`art110_art113_request_feedback_gap`）**：
   第110条严格区分六类中央/省级机关的“审查要求”（第1款）与其他机关、团体、企事业组织及公民的“审查建议”
   （第2款），而第113条的法定反馈名单精确复制第2款“提出审查建议”主体，字面遗漏第1款正式审查要求机关
   （同时注记“按照规定要求”项下配套备案审查决定作为解释/配套参考）。
3. **第107至112条 vs 第118条监察法规备案期限与审查撤销衔接空白（`art118_supervision_regulation_filing_and_review_gap`）**：
   第118条仅要求监察法规报全国人大常委会备案，既无第109条的30日期限，亦未列入第108条撤销权限或
   第110、112条审查要求/撤销程序的明列对象，仅在第111条第1款主动审查留有开放“等”字钩子（同时诚实
   注记2019年全国人大常委会关于授予国家监察委员会制定监察法规职权的决定作为配套规范背景）。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.ApplicationAndReview

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.Constitutional.LegislationLaw.RulesAndSpecialNorms
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第98至103条：规范效力位阶、变通优先、同等效力与同机关适用规则 -/

@[legal_model, legal_non_action] inductive NormHierarchyRank where
  | constitution
  | nationalLaw
  | administrativeRegulation
  | provincialLocalRegulation
  | municipalLocalRegulation
  | departmentalRule
  | provincialGovRule
  | municipalGovRule
  deriving DecidableEq, Repr

@[legal_model] def normHierarchyRanks : LegalModel (List NormHierarchyRank) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 98) "1"
       "宪法具有最高的法律效力，一切法律、行政法规、地方性法规、自治条例和单行条例、规章都不得同宪法相抵触。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 99) "1"
         "法律的效力高于行政法规、地方性法规、规章。",
         .relatedProvision, "第99条第1款确定法律高于行政法规、地方性法规、规章。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 99) "2"
         "行政法规的效力高于地方性法规、规章。",
         .relatedProvision, "第99条第2款确定行政法规高于地方性法规、规章。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 100) "1"
         "地方性法规的效力高于本级和下级地方政府规章。",
         .relatedProvision, "第100条第1款确定地方性法规高于本级和下级地方政府规章。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 100) "2"
         "省、自治区的人民政府制定的规章的效力高于本行政区域内的设区的市、自治州的人民政府制定的规章。",
         .relatedProvision, "第100条第2款确定省级政府规章高于设区市、自治州政府规章。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 102) "1"
         "部门规章之间、部门规章与地方政府规章之间具有同等效力，在各自的权限范围内施行。",
         .relatedProvision, "第102条确定部门规章与地方政府规章同等效力。"⟩]
     conclusion := "刻画第98至100条及第102条建立的规范位阶偏序（非全序，部门规章与地方性法规/地方政府规章无直接上下位关系）。"
     scopeNote := "自治条例、单行条例及经济特区法规的变通优先另见第101条。" },
   [.constitution, .nationalLaw, .administrativeRegulation, .provincialLocalRegulation,
    .municipalLocalRegulation, .departmentalRule, .provincialGovRule, .municipalGovRule]⟩

@[legal_model] def normHierarchyRankTerms : LegalModel.EnumerationMapping normHierarchyRanks :=
  { entries := [
      ("宪法", [.constitution]),
      ("法律", [.nationalLaw]),
      ("行政法规", [.administrativeRegulation]),
      ("地方性法规", [.provincialLocalRegulation, .municipalLocalRegulation]),
      ("部门规章", [.departmentalRule]),
      ("省、自治区的人民政府制定的规章", [.provincialGovRule]),
      ("设区的市、自治州的人民政府制定的规章", [.municipalGovRule])
    ] }

/-- 第98条：宪法具有最高法律效力，一切其他规范不得同宪法相抵触。 -/
@[legal_model] def art98ConstitutionalSupremacy :
    LegalModel (NormHierarchyRank → FactStatus → FactStatus) :=
  ⟨{ source := normHierarchyRanks.reading.source
     methods := [.literal]
     conclusion := "一切非宪法规范均受宪法最高效力约束，与宪法相抵触者均不具正当效力。"
     scopeNote := "仅判定合宪性约束前提；撤销权限见第108条。"
     externalFacts := ["待审规范是否与宪法相抵触。"] },
   fun rank conflictsWithConstitution => match rank with
     | .constitution => .established
     | _ => conflictsWithConstitution.not⟩

theorem art98_constitution_binds_all_other_norms (r : NormHierarchyRank) (h : r ≠ .constitution) :
    art98ConstitutionalSupremacy.expected r .established = .negated := by
  cases r <;> simp_all [art98ConstitutionalSupremacy, FactStatus.not]

/-- 第99条：法律高于行政法规、地方性法规与规章；行政法规高于地方性法规与规章。 -/
@[legal_model] def art99CentralHierarchyHigher :
    LegalModel (NormHierarchyRank → NormHierarchyRank → Bool) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 99) "1"
       "法律的效力高于行政法规、地方性法规、规章。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 99) "2"
       "行政法规的效力高于地方性法规、规章。",
       .relatedProvision, "第2款确定行政法规高于地方性法规与规章。"⟩]
     conclusion := "法律严格高于行政法规、地方性法规与各类规章；行政法规严格高于地方性法规与各类规章。"
     scopeNote := "不包含地方性法规与规章之间的位阶关系（见第100条）。" },
   fun hi lo => match hi, lo with
     | .nationalLaw, .administrativeRegulation
     | .nationalLaw, .provincialLocalRegulation
     | .nationalLaw, .municipalLocalRegulation
     | .nationalLaw, .departmentalRule
     | .nationalLaw, .provincialGovRule
     | .nationalLaw, .municipalGovRule => true
     | .administrativeRegulation, .provincialLocalRegulation
     | .administrativeRegulation, .municipalLocalRegulation
     | .administrativeRegulation, .departmentalRule
     | .administrativeRegulation, .provincialGovRule
     | .administrativeRegulation, .municipalGovRule => true
     | _, _ => false⟩

theorem art99_central_hierarchy_strict_asymmetric (a b : NormHierarchyRank) :
    art99CentralHierarchyHigher.expected a b = true →
      art99CentralHierarchyHigher.expected b a = false := by
  cases a <;> cases b <;> decide

/-- 第100条：地方性法规高于本级和下级地方政府规章；省级政府规章高于本行政区域内设区的市、自治州政府规章。 -/
@[legal_model] def art100LocalHierarchyHigher :
    LegalModel (NormHierarchyRank → NormHierarchyRank → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 100) "1"
       "地方性法规的效力高于本级和下级地方政府规章。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 100) "2"
       "省、自治区的人民政府制定的规章的效力高于本行政区域内的设区的市、自治州的人民政府制定的规章。",
       .relatedProvision, "第2款规定省级政府规章高于本行政区域内设区市、自治州政府规章。"⟩]
     conclusion := "在同一行政区域及上下级隶属关系成立的前提下，省级地方性法规高于省市两级政府规章，设区市地方性法规高于同级政府规章，省级政府规章高于设区市政府规章。"
     scopeNote := "跨省域地方性法规与异地政府规章之间不存在上下位关系。"
     externalFacts := ["两项地方规范是否处于同一行政区域或法定上下级隶属关系内。"] },
   fun hi lo sameJurisdictionChain => match hi, lo with
     | .provincialLocalRegulation, .provincialGovRule
     | .provincialLocalRegulation, .municipalGovRule
     | .municipalLocalRegulation, .municipalGovRule
     | .provincialGovRule, .municipalGovRule => sameJurisdictionChain
     | _, _ => .negated⟩

theorem art100_municipal_local_reg_not_above_provincial_gov_rule (s : FactStatus) :
    art100LocalHierarchyHigher.expected .municipalLocalRegulation .provincialGovRule s = .negated ∧
    art100LocalHierarchyHigher.expected .provincialGovRule .municipalGovRule .established = .established := by
  exact ⟨rfl, rfl⟩

/-- 第101条：自治条例/单行条例及经济特区法规依法作变通规定时，在本自治地方或本经济特区优先适用。 -/
@[legal_model] structure AdaptationPriorityFacts where
  lawfulAdaptationMade : FactStatus
  appliedWithinOwnAutonomousOrSezTerritory : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101AdaptationTerritorialPriority :
    LegalModel (AdaptationPriorityFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 101) "1"
       "自治条例和单行条例依法对法律、行政法规、地方性法规作变通规定的，在本自治地方适用自治条例和单行条例的规定。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 101) "2"
       "经济特区法规根据授权对法律、行政法规、地方性法规作变通规定的，在本经济特区适用经济特区法规的规定。",
       .relatedProvision, "第2款规定经济特区法规变通规定在本经济特区优先适用。"⟩]
     conclusion := "变通规定须以依法/依授权合法变通为前提，且仅在本自治地方或本经济特区范围内优先于被变通的上位规定适用。"
     scopeNote := "超出自治地方或经济特区地域范围不适用变通优先；变通本身须符合第85条第2款或第84条授权范围。"
     externalFacts := ["变通规定是否依法/依授权作出、案件或事项是否处于本自治地方或本经济特区范围内。"] },
   fun f => f.lawfulAdaptationMade.and f.appliedWithinOwnAutonomousOrSezTerritory⟩

theorem art101_priority_requires_lawful_adaptation_and_territory (a t : FactStatus) :
    art101AdaptationTerritorialPriority.expected ⟨a, t⟩ = .established ↔
      a = .established ∧ t = .established := by
  cases a <;> cases t <;> decide

/-- 第102条：部门规章之间、部门规章与地方政府规章之间具有同等效力，在各自权限范围内施行。 -/
@[legal_model] def art102PeerRuleEqualForce :
    LegalModel (NormHierarchyRank → NormHierarchyRank → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 102) "1"
       "部门规章之间、部门规章与地方政府规章之间具有同等效力，在各自的权限范围内施行。"
     methods := [.literal]
     conclusion := "部门规章之间、部门规章与地方政府规章之间同等效力；发生冲突不能确定适用时交由国务院裁决（第106条第1款第3项）。"
     scopeNote := "省级政府规章与设区市政府规章之间非同等效力（见第100条第2款）。"
     externalFacts := ["两项规章是否均在各自法定权限范围内施行。"] },
   fun a b withinRespectiveRemits => match a, b with
     | .departmentalRule, .departmentalRule
     | .departmentalRule, .provincialGovRule
     | .departmentalRule, .municipalGovRule
     | .provincialGovRule, .departmentalRule
     | .municipalGovRule, .departmentalRule => withinRespectiveRemits
     | _, _ => .negated⟩

theorem art102_departmental_and_local_rules_equal_force :
    art102PeerRuleEqualForce.expected .departmentalRule .provincialGovRule .established = .established ∧
    art102PeerRuleEqualForce.expected .departmentalRule .municipalGovRule .established = .established ∧
    art102PeerRuleEqualForce.expected .provincialGovRule .municipalGovRule .established = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第103条：同一机关制定的规范，特别规定优先于一般规定，新的规定优先于旧的规定。 -/
@[legal_model] structure SameOrganConflictInput where
  sameEnactingOrgan : FactStatus
  firstIsSpecialSecondGeneral : Bool
  firstIsNewerSecondOlder : Bool
  deriving DecidableEq, Repr

/-- 第103条返回 `Option Bool`：`some true` 选第一条，`some false` 选第二条，`none` 表示新一般与旧特别方向相反须转裁决（第105至106条）或非同机关/未决。 -/
@[legal_model] def art103SameOrganSelection : LegalModel (SameOrganConflictInput → Option Bool) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 103) "1"
       "同一机关制定的法律、行政法规、地方性法规、自治条例和单行条例、规章，特别规定与一般规定不一致的，适用特别规定；新的规定与旧的规定不一致的，适用新的规定。"
     methods := [.literal]
     conclusion := "同一机关制定且特别与新旧不冲突时直接择一适用（新特别压倒旧一般）；新一般与旧特别方向相反时本条不能自决，须转第105、106条裁决。"
     scopeNote := "仅处理同一机关制定的两项不一致规范；新一般与旧特别分歧忠实留空（none）。"
     externalFacts := ["是否同一机关制定及特别/一般、新/旧关系。"] },
   fun i =>
     if i.sameEnactingOrgan != .established then none
     else if i.firstIsSpecialSecondGeneral == i.firstIsNewerSecondOlder then
       some i.firstIsSpecialSecondGeneral
     else none⟩

theorem art103_new_general_vs_old_special_unresolved :
    art103SameOrganSelection.expected ⟨.established, true, true⟩ = some true ∧
    art103SameOrganSelection.expected ⟨.established, false, false⟩ = some false ∧
    art103SameOrganSelection.expected ⟨.established, true, false⟩ = none ∧
    art103SameOrganSelection.expected ⟨.established, false, true⟩ = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第107至108条：改变或撤销的五项法定事由与七项机关权限矩阵 -/

@[legal_model, legal_non_action] inductive AlterationRevocationGround where
  | ultraVires
  | lowerViolatesHigher
  | conflictingRulesAdjudicated
  | ruleDeemedInappropriate
  | proceduralViolation
  deriving DecidableEq, Repr

@[legal_model] def alterationRevocationGrounds : LegalModel (List AlterationRevocationGround) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 107) "1"
       "法律、行政法规、地方性法规、自治条例和单行条例、规章有下列情形之一的，由有关机关依照本法第一百零八条规定的权限予以改变或者撤销：\n（一）超越权限的；\n（二）下位法违反上位法规定的；\n（三）规章之间对同一事项的规定不一致，经裁决应当改变或者撤销一方的规定的；\n（四）规章的规定被认为不适当，应当予以改变或者撤销的；\n（五）违背法定程序的。"
     methods := [.literal]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 107) "1.1" "（一）超越权限的；", .relatedProvision, "第1项"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 107) "1.2" "（二）下位法违反上位法规定的；", .relatedProvision, "第2项"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 107) "1.3" "（三）规章之间对同一事项的规定不一致，经裁决应当改变或者撤销一方的规定的；", .relatedProvision, "第3项"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 107) "1.4" "（四）规章的规定被认为不适当，应当予以改变或者撤销的；", .relatedProvision, "第4项"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 107) "1.5" "（五）违背法定程序的。", .relatedProvision, "第5项"⟩]
     conclusion := "第107条列明五项改变或者撤销事由，其中第3、4项专指规章。"
     scopeNote := "监察法规未列入本条主语清单。" },
   [.ultraVires, .lowerViolatesHigher, .conflictingRulesAdjudicated,
    .ruleDeemedInappropriate, .proceduralViolation]⟩

@[legal_model] def alterationRevocationGroundTerms :
    LegalModel.EnumerationMapping alterationRevocationGrounds :=
  { entries := [
      ("超越权限的", [.ultraVires]),
      ("下位法违反上位法规定的", [.lowerViolatesHigher]),
      ("规章之间对同一事项的规定不一致，经裁决应当改变或者撤销一方的规定的", [.conflictingRulesAdjudicated]),
      ("规章的规定被认为不适当，应当予以改变或者撤销的", [.ruleDeemedInappropriate]),
      ("违背法定程序的", [.proceduralViolation])
    ] }

@[legal_model] def art107GroundAppliesToNonRule :
    LegalModel (AlterationRevocationGround → Bool) :=
  ⟨{ source := alterationRevocationGrounds.reading.source
     methods := [.literal]
     conclusion := "超越权限、下位法违反上位法及违背法定程序适用于各类规范；第3、4项仅适用于规章。"
     scopeNote := "非规章不适用第3、4项规章专属事由。" },
   fun g => match g with
     | .conflictingRulesAdjudicated | .ruleDeemedInappropriate => false
     | _ => true⟩

theorem art107_rule_only_grounds_excluded_for_statutes (g : AlterationRevocationGround) :
    art107GroundAppliesToNonRule.expected g = false ↔
      g = .conflictingRulesAdjudicated ∨ g = .ruleDeemedInappropriate := by
  cases g <;> decide

/-- 第108条涉及的监督主体类别。 -/
@[legal_model, legal_non_action] inductive SupervisionActor where
  | npc
  | npcsc
  | stateCouncil
  | provincialPeoplesCongress
  | localNpcsc
  | provincialGovernment
  | authorizingOrgan
  deriving DecidableEq, Repr

@[legal_model] def supervisionActors : LegalModel (List SupervisionActor) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 108) "1"
       "改变或者撤销法律、行政法规、地方性法规、自治条例和单行条例、规章的权限是：\n（一）全国人民代表大会有权改变或者撤销它的常务委员会制定的不适当的法律，有权撤销全国人民代表大会常务委员会批准的违背宪法和本法第八十五条第二款规定的自治条例和单行条例；\n（二）全国人民代表大会常务委员会有权撤销同宪法和法律相抵触的行政法规，有权撤销同宪法、法律和行政法规相抵触的地方性法规，有权撤销省、自治区、直辖市的人民代表大会常务委员会批准的违背宪法和本法第八十五条第二款规定的自治条例和单行条例；\n（三）国务院有权改变或者撤销不适当的部门规章和地方政府规章；\n（四）省、自治区、直辖市的人民代表大会有权改变或者撤销它的常务委员会制定的和批准的不适当的地方性法规；\n（五）地方人民代表大会常务委员会有权撤销本级人民政府制定的不适当的规章；\n（六）省、自治区的人民政府有权改变或者撤销下一级人民政府制定的不适当的规章；\n（七）授权机关有权撤销被授权机关制定的超越授权范围或者违背授权目的的法规，必要时可以撤销授权。"
     methods := [.literal]
     conclusion := "第108条七项明确分配七类监督机关的改变或撤销权限。"
     scopeNote := "前三项复用于宪法已登记中央机关身份。" },
   [.npc, .npcsc, .stateCouncil, .provincialPeoplesCongress,
    .localNpcsc, .provincialGovernment, .authorizingOrgan]⟩

@[legal_model] def supervisionActorTerms : LegalModel.EnumerationMapping supervisionActors :=
  { entries := [
      ("全国人民代表大会", [.npc]),
      ("全国人民代表大会常务委员会", [.npcsc]),
      ("国务院", [.stateCouncil]),
      ("省、自治区、直辖市的人民代表大会", [.provincialPeoplesCongress]),
      ("地方人民代表大会常务委员会", [.localNpcsc]),
      ("省、自治区的人民政府", [.provincialGovernment]),
      ("授权机关", [.authorizingOrgan])
    ] }

@[legal_model, legal_organization_use] def supervisionActorRefs :
    OrganizationReferences supervisionActorTerms :=
  ⟨fun
    | .npc => some (.organization npcOrgId)
    | .npcsc => some (.organization npcscOrgId)
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | _ => none⟩

/-- 第108条与第110至112、118条共用的被审查/被撤销规范对象类型（严格区分全国人大常委会批准与省级人大常委会批准的自治条例/单行条例，并单列监察法规以检验缺口）。 -/
@[legal_model, legal_non_action] inductive SupervisedNormTarget where
  | npcscLaw
  | adminRegulation
  | localRegulation
  | npcscApprovedAutonomousReg
  | provincialApprovedAutonomousReg
  | departmentalRule
  | localGovRule
  | delegatedRegulation
  | supervisionRegulation
  deriving DecidableEq, Repr

@[legal_model] def supervisedNormTargets : LegalModel (List SupervisedNormTarget) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 108) "1.1"
       "（一）全国人民代表大会有权改变或者撤销它的常务委员会制定的不适当的法律，有权撤销全国人民代表大会常务委员会批准的违背宪法和本法第八十五条第二款规定的自治条例和单行条例；"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 108) "1.2"
         "（二）全国人民代表大会常务委员会有权撤销同宪法和法律相抵触的行政法规，有权撤销同宪法、法律和行政法规相抵触的地方性法规，有权撤销省、自治区、直辖市的人民代表大会常务委员会批准的违背宪法和本法第八十五条第二款规定的自治条例和单行条例；",
         .relatedProvision, "第108条第2项列明行政法规、地方性法规与省级人大常委会批准的自治/单行条例。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 108) "1.3"
         "（三）国务院有权改变或者撤销不适当的部门规章和地方政府规章；",
         .relatedProvision, "第108条第3项列明部门规章与地方政府规章。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 108) "1.7"
         "（七）授权机关有权撤销被授权机关制定的超越授权范围或者违背授权目的的法规，必要时可以撤销授权。",
         .relatedProvision, "第108条第7项列明被授权机关制定的法规。"⟩,
       ⟨art118SupervisionRegulation.reading.source, .relatedProvision,
         "第118条引入监察法规以对照其是否落入第108、110至112条。"⟩]
     conclusion := "将第108条各分项的靶标规范精确区分（尤其将全国人大常委会批准与省级人大常委会批准的自治/单行条例分列），并纳入第118条监察法规以作无隐藏对照。"
     scopeNote := "全国人大常委会批准的自治条例和单行条例即自治区的自治条例和单行条例（第85条第1款）。" },
   [.npcscLaw, .adminRegulation, .localRegulation, .npcscApprovedAutonomousReg,
    .provincialApprovedAutonomousReg, .departmentalRule, .localGovRule,
    .delegatedRegulation, .supervisionRegulation]⟩

@[legal_model] def supervisedNormTargetTerms :
    LegalModel.EnumerationMapping supervisedNormTargets :=
  { entries := [
      ("不适当的法律", [.npcscLaw]),
      ("行政法规", [.adminRegulation]),
      ("地方性法规", [.localRegulation]),
      ("全国人民代表大会常务委员会批准的", [.npcscApprovedAutonomousReg]),
      ("省、自治区、直辖市的人民代表大会常务委员会批准的", [.provincialApprovedAutonomousReg]),
      ("部门规章", [.departmentalRule]),
      ("地方政府规章", [.localGovRule]),
      ("被授权机关制定的", [.delegatedRegulation]),
      ("监察法规", [.supervisionRegulation])
    ] }

/-- 第108条返回 `(有权改变, 有权撤销)`。精确反映第108条七项对“改变或者撤销”与“仅撤销”的区分，
并忠实反映：对全国人大常委会批准的自治条例/单行条例，仅全国人大有权撤销，常委会自身无权撤销；
且第108条全文未赋予任何机关撤销监察法规的权限。 -/
@[legal_model] def art108SupervisionCompetence :
    LegalModel (SupervisionActor → SupervisedNormTarget → Bool × Bool) :=
  ⟨{ source := supervisionActors.reading.source
     methods := [.literal]
     conclusion := "严格按第108条七项分配改变权与撤销权：常委会无权撤销其自身批准的自治区自治/单行条例（专属全国人大）；第108条字面亦未覆盖监察法规。"
     scopeNote := "第108条第7项“必要时可以撤销授权”独立于规范撤销权。" },
   fun actor target => match actor, target with
     | .npc, .npcscLaw => (true, true)
     | .npc, .npcscApprovedAutonomousReg => (false, true)
     | .npcsc, .adminRegulation => (false, true)
     | .npcsc, .localRegulation => (false, true)
     | .npcsc, .provincialApprovedAutonomousReg => (false, true)
     | .stateCouncil, .departmentalRule => (true, true)
     | .stateCouncil, .localGovRule => (true, true)
     | .provincialPeoplesCongress, .localRegulation => (true, true)
     | .localNpcsc, .localGovRule => (false, true)
     | .provincialGovernment, .localGovRule => (true, true)
     | .authorizingOrgan, .delegatedRegulation => (false, true)
     | _, _ => (false, false)⟩

theorem art108_npcsc_cannot_revoke_its_own_approved_autonomous_reg :
    (art108SupervisionCompetence.expected .npc .npcscApprovedAutonomousReg).2 = true ∧
    (art108SupervisionCompetence.expected .npcsc .npcscApprovedAutonomousReg).2 = false ∧
    (art108SupervisionCompetence.expected .npcsc .provincialApprovedAutonomousReg).2 = true := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第109条：公布后三十日内备案与五项报送/接收/变通说明规则 -/

@[legal_model, legal_non_action] inductive FilingNormCategory where
  | adminReg
  | provincialLocalReg
  | municipalLocalReg
  | prefectureCountyAutonomousReg
  | departmentalRule
  | provincialGovRule
  | municipalGovRule
  | delegatedSpecialZoneReg
  deriving DecidableEq, Repr

@[legal_model] def filingNormCategories : LegalModel (List FilingNormCategory) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 109) "1"
       "行政法规、地方性法规、自治条例和单行条例、规章应当在公布后的三十日内依照下列规定报有关机关备案：\n（一）行政法规报全国人民代表大会常务委员会备案；\n（二）省、自治区、直辖市的人民代表大会及其常务委员会制定的地方性法规，报全国人民代表大会常务委员会和国务院备案；设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规，由省、自治区的人民代表大会常务委员会报全国人民代表大会常务委员会和国务院备案；\n（三）自治州、自治县的人民代表大会制定的自治条例和单行条例，由省、自治区、直辖市的人民代表大会常务委员会报全国人民代表大会常务委员会和国务院备案；自治条例、单行条例报送备案时，应当说明对法律、行政法规、地方性法规作出变通的情况；\n（四）部门规章和地方政府规章报国务院备案；地方政府规章应当同时报本级人民代表大会常务委员会备案；设区的市、自治州的人民政府制定的规章应当同时报省、自治区的人民代表大会常务委员会和人民政府备案；\n（五）根据授权制定的法规应当报授权决定规定的机关备案；经济特区法规、浦东新区法规、海南自由贸易港法规报送备案时，应当说明变通的情况。"
     methods := [.literal]
     conclusion := "第109条在公布后30日内按五项分别规定各类规范的备案报送主体、接收机关及变通说明义务。"
     scopeNote := "本条第3项与第5项设定变通情况强制说明义务；不含监察法规（见第118条）。" },
   [.adminReg, .provincialLocalReg, .municipalLocalReg, .prefectureCountyAutonomousReg,
    .departmentalRule, .provincialGovRule, .municipalGovRule, .delegatedSpecialZoneReg]⟩

@[legal_model] def filingNormCategoryTerms : LegalModel.EnumerationMapping filingNormCategories :=
  { entries := [
      ("行政法规", [.adminReg]),
      ("省、自治区、直辖市的人民代表大会及其常务委员会制定的地方性法规", [.provincialLocalReg]),
      ("设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规", [.municipalLocalReg]),
      ("自治州、自治县的人民代表大会制定的自治条例和单行条例", [.prefectureCountyAutonomousReg]),
      ("部门规章", [.departmentalRule]),
      ("地方政府规章", [.provincialGovRule]),
      ("设区的市、自治州的人民政府制定的规章", [.municipalGovRule]),
      ("根据授权制定的法规", [.delegatedSpecialZoneReg])
    ] }

@[legal_model] structure Art109FilingFacts where
  category : FilingNormCategory
  publishedDate : Ymd
  filedDate : Ymd
  sentToRequiredRecipients : FactStatus
  adaptationExplained : FactStatus
  deriving DecidableEq, Repr

/-- 第109条：自公布之日起30日内报送对应接收机关；自治/单行条例及授权特区法规另须说明变通情况。 -/
@[legal_model] def art109FilingCompliance : LegalModel (Art109FilingFacts → FactStatus) :=
  ⟨{ source := filingNormCategories.reading.source
     methods := [.literal]
     conclusion := "须满足公布后30日内（含第30日，精确公历日序）报送全部法定接收机关，且第3、5项类别须附变通情况说明。"
     scopeNote := "日期无效或倒序保留未决。"
     externalFacts := ["公布日、备案日、法定接收机关齐备状态及变通说明情况。"] },
   fun f =>
     let timely :=
       if !f.publishedDate.valid || !f.filedDate.valid || f.filedDate.lt f.publishedDate then .undetermined
       else match f.publishedDate.addDays? 30 with
         | none => .undetermined
         | some lim => FactStatus.ofBool (f.filedDate.le lim)
     let explainGate := match f.category with
       | .prefectureCountyAutonomousReg | .delegatedSpecialZoneReg => f.adaptationExplained
       | _ => .established
     FactStatus.all [timely, f.sentToRequiredRecipients, explainGate]⟩

theorem art109_thirty_day_and_adaptation_explanation_required :
    art109FilingCompliance.expected ⟨.adminReg, ⟨2025, 3, 1⟩, ⟨2025, 3, 31⟩, .established, .negated⟩ = .established ∧
    art109FilingCompliance.expected ⟨.adminReg, ⟨2025, 3, 1⟩, ⟨2025, 4, 1⟩, .established, .established⟩ = .negated ∧
    art109FilingCompliance.expected ⟨.delegatedSpecialZoneReg, ⟨2025, 3, 1⟩, ⟨2025, 3, 15⟩, .established, .negated⟩ = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第110至113条：审查要求与审查建议、主动审查、两个月反馈与撤销程序及两项核心反例 -/

@[legal_model, legal_non_action] inductive ReviewInitiator where
  | stateCouncil
  | centralMilitaryCommission
  | nationalSupervisionCommission
  | supremeCourt
  | supremeProcuratorate
  | provincialNpcsc
  | otherStateOrgan
  | socialGroup
  | enterpriseOrInstitution
  | citizen
  deriving DecidableEq, Repr

@[legal_model] def reviewInitiators : LegalModel (List ReviewInitiator) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 110) "1"
       "国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院和各省、自治区、直辖市的人民代表大会常务委员会认为行政法规、地方性法规、自治条例和单行条例同宪法或者法律相抵触，或者存在合宪性、合法性问题的，可以向全国人民代表大会常务委员会书面提出进行审查的要求，由全国人民代表大会有关的专门委员会和常务委员会工作机构进行审查、提出意见。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 110) "2"
       "前款规定以外的其他国家机关和社会团体、企业事业组织以及公民认为行政法规、地方性法规、自治条例和单行条例同宪法或者法律相抵触的，可以向全国人民代表大会常务委员会书面提出进行审查的建议，由常务委员会工作机构进行审查；必要时，送有关的专门委员会进行审查、提出意见。",
       .relatedProvision, "第2款列举提出审查建议的四类主体。"⟩]
     conclusion := "第110条严格区隔第1款六类提出“审查要求”的机关与第2款四类提出“审查建议”的主体。"
     scopeNote := "审查要求由有关专门委员会和工作机构审查；审查建议由工作机构审查、必要时送专门委员会。" },
   [.stateCouncil, .centralMilitaryCommission, .nationalSupervisionCommission,
    .supremeCourt, .supremeProcuratorate, .provincialNpcsc,
    .otherStateOrgan, .socialGroup, .enterpriseOrInstitution, .citizen]⟩

@[legal_model] def reviewInitiatorTerms : LegalModel.EnumerationMapping reviewInitiators :=
  { entries := [
      ("国务院", [.stateCouncil]),
      ("中央军事委员会", [.centralMilitaryCommission]),
      ("国家监察委员会", [.nationalSupervisionCommission]),
      ("最高人民法院", [.supremeCourt]),
      ("最高人民检察院", [.supremeProcuratorate]),
      ("各省、自治区、直辖市的人民代表大会常务委员会", [.provincialNpcsc]),
      ("其他国家机关", [.otherStateOrgan]),
      ("社会团体", [.socialGroup]),
      ("企业事业组织", [.enterpriseOrInstitution]),
      ("公民", [.citizen])
    ] }

@[legal_model, legal_organization_use] def reviewInitiatorRefs :
    OrganizationReferences reviewInitiatorTerms :=
  ⟨fun
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)
    | .nationalSupervisionCommission => some (.organization nationalSupervisionCommissionOrgId)
    | .supremeCourt => some (.organization supremeCourtOrgId)
    | .supremeProcuratorate => some (.organization supremeProcuratorateOrgId)
    | .socialGroup => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

/-- 第110条：判定某主体针对某规范靶标能否提出审查要求（`true` 为第1款要求，`false` 为第2款建议）以及靶标是否被第110条明文覆盖。
注意：第110条明文靶标仅含行政法规、地方性法规、自治条例和单行条例，不含监察法规。 -/
@[legal_model] def art110ReviewChannel :
    LegalModel (ReviewInitiator → SupervisedNormTarget → Bool × Bool) :=
  ⟨{ source := reviewInitiators.reading.source
     methods := [.literal, .systematic]
     supporting := reviewInitiators.reading.supporting
     conclusion := "第一分量标识是否属第1款审查要求（true）而非第2款审查建议（false）；第二分量标识靶标规范是否属第110条明文列举的四类对象。"
     scopeNote := "自治条例和单行条例包含全国人大常委会批准与省级人大常委会批准两类；监察法规未在明文列举之列。" },
   fun who target =>
     let isFormalRequest := match who with
       | .stateCouncil | .centralMilitaryCommission | .nationalSupervisionCommission
       | .supremeCourt | .supremeProcuratorate | .provincialNpcsc => true
       | _ => false
     let targetCovered := match target with
       | .adminRegulation | .localRegulation
       | .npcscApprovedAutonomousReg | .provincialApprovedAutonomousReg => true
       | _ => false
     (isFormalRequest, targetCovered)⟩

theorem art110_six_organs_request_and_target_scope :
    art110ReviewChannel.expected .stateCouncil .adminRegulation = (true, true) ∧
    art110ReviewChannel.expected .citizen .adminRegulation = (false, true) ∧
    art110ReviewChannel.expected .stateCouncil .npcscApprovedAutonomousReg = (true, true) ∧
    art110ReviewChannel.expected .citizen .supervisionRegulation = (false, false) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第111条：主动审查与专项审查权限范围。第1款对全国人大专门委员会和常委会工作机构使用开放“等”字；
第2款对国务院备案审查工作机构明列地方性法规、自治/单行条例、部门规章和省级政府规章。 -/
@[legal_model] def art111ActiveReviewScope :
    LegalModel (Bool → SupervisedNormTarget → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 111) "1"
       "全国人民代表大会专门委员会、常务委员会工作机构可以对报送备案的行政法规、地方性法规、自治条例和单行条例等进行主动审查，并可以根据需要进行专项审查。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 111) "2"
       "国务院备案审查工作机构可以对报送备案的地方性法规、自治条例和单行条例，部门规章和省、自治区、直辖市的人民政府制定的规章进行主动审查，并可以根据需要进行专项审查。",
       .relatedProvision, "第2款规定国务院备案审查工作机构主动审查与专项审查对象。"⟩]
     conclusion := "全国人大侧（true）对四类明列规范明确具备主动/专项审查权，对监察法规因“等”字保留开放未决（undetermined）；国务院侧（false）明确覆盖地方性法规、自治/单行条例、部门规章及省级政府规章，不覆盖监察法规。"
     scopeNote := "第1款“等”字是否涵盖监察法规须结合2019年常委会授权决定及2023年备案审查决定另核。" },
   fun isNpcSide target =>
     if isNpcSide then
       match target with
       | .adminRegulation | .localRegulation
       | .npcscApprovedAutonomousReg | .provincialApprovedAutonomousReg => .established
       | .supervisionRegulation => .undetermined
       | _ => .negated
     else
       match target with
       | .localRegulation | .npcscApprovedAutonomousReg | .provincialApprovedAutonomousReg
       | .departmentalRule | .localGovRule => .established
       | _ => .negated⟩

theorem art111_npc_et_al_leaves_supervision_reg_open :
    art111ActiveReviewScope.expected true .adminRegulation = .established ∧
    art111ActiveReviewScope.expected true .supervisionRegulation = .undetermined ∧
    art111ActiveReviewScope.expected false .supervisionRegulation = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第112条第1款：制定机关两个公历月内（`Ymd.addMonthsClamped? 2`）研究反馈义务。 -/
@[legal_model] def art112TwoMonthFeedbackTimely : LegalModel (Ymd → Ymd → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 112) "1"
       "全国人民代表大会专门委员会、常务委员会工作机构在审查中认为行政法规、地方性法规、自治条例和单行条例同宪法或者法律相抵触，或者存在合宪性、合法性问题的，可以向制定机关提出书面审查意见；也可以由宪法和法律委员会与有关的专门委员会、常务委员会工作机构召开联合审查会议，要求制定机关到会说明情况，再向制定机关提出书面审查意见。制定机关应当在两个月内研究提出是否修改或者废止的意见，并向全国人民代表大会宪法和法律委员会、有关的专门委员会或者常务委员会工作机构反馈。"
     methods := [.literal]
     conclusion := "制定机关须自收到书面审查意见日起两个公历月内（含界日，无对应日取月末）研究提出意见并反馈。"
     scopeNote := "日期无效或倒序保留未决，不作节假日顺延。"
     externalFacts := ["书面审查意见送达日与制定机关反馈日。"] },
   fun opinionDate feedbackDate =>
     if !opinionDate.valid || !feedbackDate.valid || feedbackDate.lt opinionDate then .undetermined
     else match opinionDate.addMonthsClamped? 2 with
       | none => .undetermined
       | some lim => FactStatus.ofBool (feedbackDate.le lim)⟩

/-- 第112条第2至3款：制定机关按意见修改废止的审查终止；拒不修改废止的，统一向委员长会议提出撤销议案
并由委员长会议决定提请全国人大常委会审议决定（返回路由接收决定机关 `Option SupervisionActor`）。 -/
@[legal_model] def art112RefusalRevocationRoute :
    LegalModel (SupervisedNormTarget → Bool → Option SupervisionActor) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 112) "3"
       "全国人民代表大会宪法和法律委员会、有关的专门委员会、常务委员会工作机构经审查认为行政法规、地方性法规、自治条例和单行条例同宪法或者法律相抵触，或者存在合宪性、合法性问题需要修改或者废止，而制定机关不予修改或者废止的，应当向委员长会议提出予以撤销的议案、建议，由委员长会议决定提请常务委员会会议审议决定。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 112) "2"
       "全国人民代表大会宪法和法律委员会、有关的专门委员会、常务委员会工作机构根据前款规定，向制定机关提出审查意见，制定机关按照所提意见对行政法规、地方性法规、自治条例和单行条例进行修改或者废止的，审查终止。",
       .relatedProvision, "第2款规定制定机关依意见修改废止时审查终止。"⟩]
     conclusion := "对明列的四类规范（含全国人大常委会批准的自治区自治条例和单行条例），制定机关拒不修改废止时，第112条第3款不区分批准机关，一律路由至全国人大常委会审议决定撤销；未涵盖监察法规，亦未设移送全国人大的分支。"
     scopeNote := "与第108条第1项联合检验，揭示自治区自治/单行条例撤销程序死锁。" },
   fun target enactingOrganAmended =>
     if enactingOrganAmended then none
     else match target with
       | .adminRegulation | .localRegulation
       | .npcscApprovedAutonomousReg | .provincialApprovedAutonomousReg => some .npcsc
       | _ => none⟩

/-- **核心反例证明 1（第108条第1项 vs 第112条第3款程序死锁）**：
对于全国人大常委会批准的自治区自治条例/单行条例，当审查认为违背宪法和第85条第2款且制定机关不予修改废止时：
1. 第110条第1款允许正式提出审查要求；
2. 第112条第3款强制路由至全国人大常委会（`some .npcsc`）审议决定撤销，且无移送全国人大的出口；
3. 但第108条第1至2项明确否定全国人大常委会的撤销权（`false`），并将该撤销权排他性授予全国人民代表大会（`true`）。 -/
theorem art108_art112_autonomous_region_revocation_deadlock :
    art112RefusalRevocationRoute.expected .npcscApprovedAutonomousReg false = some .npcsc ∧
    (art108SupervisionCompetence.expected .npcsc .npcscApprovedAutonomousReg).2 = false ∧
    (art108SupervisionCompetence.expected .npc .npcscApprovedAutonomousReg).2 = true ∧
    (art110ReviewChannel.expected .stateCouncil .npcscApprovedAutonomousReg).2 = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem art112_two_month_feedback_boundary (op fb lim : Ymd)
    (hop : op.valid = true) (hfb : fb.valid = true) (hord : fb.lt op = false)
    (hadd : op.addMonthsClamped? 2 = some lim) :
    art112TwoMonthFeedbackTimely.expected op fb = .established ↔ fb.le lim = true := by
  simp only [art112TwoMonthFeedbackTimely, hop, hfb, hord, hadd, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, FactStatus.ofBool]
  cases h : fb.le lim <;> simp

example : art112TwoMonthFeedbackTimely.expected ⟨2024, 12, 31⟩ ⟨2025, 2, 28⟩ = .established ∧
    art112TwoMonthFeedbackTimely.expected ⟨2024, 12, 31⟩ ⟨2025, 3, 1⟩ = .negated := by decide

/-- 第113条：审查情况反馈对象（字面精确对应第110条第2款提出“审查建议”的四类主体，未覆盖第110条第1款
提出“审查要求”的六类中央与省级机关）。 -/
@[legal_model] def art113LiteralFeedbackDuty : LegalModel (ReviewInitiator → Bool) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 113) "1"
       "全国人民代表大会有关的专门委员会、常务委员会工作机构应当按照规定要求，将审查情况向提出审查建议的国家机关、社会团体、企业事业组织以及公民反馈，并可以向社会公开。"
     methods := [.literal]
     supporting := [⟨reviewInitiators.reading.source, .relatedProvision, "对照第110条第1款正式审查要求主体与第2款审查建议主体。"⟩]
     conclusion := "按第113条严格文义，法定反馈对象精确限定于“提出审查建议的国家机关、社会团体、企业事业组织以及公民”（第110条第2款四类主体），未明列第110条第1款提出“审查要求”的国务院、中央军委、国家监委、两高及省级人大常委会。"
     scopeNote := "实务中“按照规定要求”可衔接全国人大常委会2023年关于完善和加强备案审查制度的决定补充反馈程序，本定理忠实刻画立法法本法文本层面的反馈缺口供法学复核。" },
   fun who => match who with
     | .otherStateOrgan | .socialGroup | .enterpriseOrInstitution | .citizen => true
     | .stateCouncil | .centralMilitaryCommission | .nationalSupervisionCommission
     | .supremeCourt | .supremeProcuratorate | .provincialNpcsc => false⟩

/-- **核心反例证明 2（第110条第1至2款 vs 第113条反馈主体遗漏）**：
凡属第110条第1款有权提出正式审查要求的六类宪法机关，均未被第113条字面反馈名单覆盖（`false`），
而第110条第2款提出审查建议的全部四类主体均受第113条明文反馈保障（`true`）。 -/
theorem art110_art113_request_feedback_gap (who : ReviewInitiator) :
    (art110ReviewChannel.expected who .adminRegulation).1 = true ↔
      art113LiteralFeedbackDuty.expected who = false := by
  cases who <;> decide

/-! ## 第114至116条：其他备案机关审查程序、衔接联动移送与规范清理及监察法规缺口定理 -/

@[legal_model] structure OtherFilingOrganReviewFacts where
  prescribedByReceivingOrgan : FactStatus
  followsLegalSystemUnityPrinciple : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art114OtherOrganReviewProcedure :
    LegalModel (OtherFilingOrganReviewFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 114) "1"
       "其他接受备案的机关对报送备案的地方性法规、自治条例和单行条例、规章的审查程序，按照维护法制统一的原则，由接受备案的机关规定。"
     methods := [.literal]
     conclusion := "全国人大常委会以外的接受备案机关须按维护法制统一原则制定其自身备案审查程序。"
     scopeNote := "不替代第108条撤销权限划分。"
     externalFacts := ["是否由接受备案机关规定及是否遵循维护法制统一原则。"] },
   fun f => f.prescribedByReceivingOrgan.and f.followsLegalSystemUnityPrinciple⟩

theorem art114_other_organ_procedure_iff (p u : FactStatus) :
    art114OtherOrganReviewProcedure.expected ⟨p, u⟩ = .established ↔
      p = .established ∧ u = .established := by
  cases p <;> cases u <;> decide

@[legal_model] structure ReviewLinkageTransferFacts where
  belongsToOtherOrganCompetence : Bool
  transferredTimelyToCompetentOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art115LinkageAndTransfer : LegalModel (ReviewLinkageTransferFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 115) "1"
       "备案审查机关应当建立健全备案审查衔接联动机制，对应当由其他机关处理的审查要求或者审查建议，及时移送有关机关处理。"
     methods := [.literal]
     conclusion := "凡属应当由其他机关处理的审查要求或审查建议，备案审查机关必须通过衔接联动机制及时移送有关机关处理。"
     scopeNote := "注意本条并列提及“审查要求或者审查建议”，与第113条单列“审查建议”形成对照。"
     externalFacts := ["是否应由其他机关处理及是否已及时移送。"] },
   fun f => if f.belongsToOtherOrganCompetence then f.transferredTimelyToCompetentOrgan else .established⟩

theorem art115_out_of_remit_request_must_be_transferred :
    art115LinkageAndTransfer.expected ⟨true, .negated⟩ = .negated ∧
    art115LinkageAndTransfer.expected ⟨true, .established⟩ = .established ∧
    art115LinkageAndTransfer.expected ⟨false, .negated⟩ = .established := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model] structure NormCleanupFacts where
  conductedByEnactingOrgan : FactStatus
  guidedByUnityAndReformNeeds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art116NormCleanupDuty : LegalModel (NormCleanupFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 116) "1"
       "对法律、行政法规、地方性法规、自治条例和单行条例、规章和其他规范性文件，制定机关根据维护法制统一的原则和改革发展的需要进行清理。"
     methods := [.literal]
     conclusion := "各类规范（含其他规范性文件）均由制定机关根据维护法制统一原则和改革发展需要进行清理。"
     scopeNote := "涵盖本法前章未列举的“其他规范性文件”。"
     externalFacts := ["清理主体是否为制定机关、是否依据维护法制统一原则和改革发展需要。"] },
   fun f => f.conductedByEnactingOrgan.and f.guidedByUnityAndReformNeeds⟩

theorem art116_cleanup_iff (e g : FactStatus) :
    art116NormCleanupDuty.expected ⟨e, g⟩ = .established ↔
      e = .established ∧ g = .established := by
  cases e <;> cases g <;> decide

/-- **核心反例证明 3（第107至112条 vs 第118条监察法规备案期限与审查撤销衔接空白）**：
仅就《立法法》自身文本而言，国家监察委员会制定的监察法规：
1. 在第118条无明确备案日数上限（`none`，区别于第109条、第119条的30日）；
2. 在第108条没有任何机关（包括全国人大和全国人大常委会）被明文授予撤销权限；
3. 在第110条审查要求/审查建议及第112条第3款撤销程序中均未列名；
4. 仅在第111条第1款全国人大侧主动审查中借开放“等”字保留未决钩子（`undetermined`）。
注：2019年全国人大常委会关于授予国家监察委员会制定监察法规职权的决定已另作撤销权规定，
故本定理如实刻画《立法法》本法文本内的结构缺口，交由法学复核结合配套授权决定定性。 -/
theorem art118_supervision_regulation_filing_and_review_gap
    (actor : SupervisionActor) (who : ReviewInitiator) (f : SupervisionRegulationFacts) :
    (art118SupervisionRegulation.expected f).2 = none ∧
    (art108SupervisionCompetence.expected actor .supervisionRegulation).2 = false ∧
    (art110ReviewChannel.expected who .supervisionRegulation).2 = false ∧
    art112RefusalRevocationRoute.expected .supervisionRegulation false = none ∧
    art111ActiveReviewScope.expected true .supervisionRegulation = .undetermined := by
  cases actor <;> cases who <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Constitutional.LegislationLaw.ApplicationAndReview

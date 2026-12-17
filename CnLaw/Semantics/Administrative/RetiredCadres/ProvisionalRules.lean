import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：《全国人民代表大会常务委员会关于批准〈国务院关于老干部离职休养的暂行规定〉的决议》
（`cn_04_003`，1980-09-29 通过）及所附《国务院关于老干部离职休养的暂行规定》（1980-09-29 批准，1980-10-07 国务院公布施行）

## 法源版本与核对口径
- 决议本体：以全国人大网镜像 `lexifina/china-law@8cfb75cf`（`flk_id: 2c909fdd678bf17901678bf5ac1c007d`）所载 1980-09-29 文本为准；
  共产党员网同页所载决议正文与镜像逐字一致，仅标题（省去“第五届”）与括号日期行存在非实质异文（双语映射中已逐项说明）。
- 所附《国务院关于老干部离职休养的暂行规定》全文：逐字核对自共产党员网官方公开全文
  （`https://www.12371.cn/2021/02/01/ARTI1612173208522794.shtml`）。
- 历史沿革边界：本模块严格限定于 1980 年决议及暂行规定文本；1980 年之后是否另有修订、补充或替代性规范，须另行核查，不在本模块中自行推定。

## 已建模条款与阅读导航
1. 决议本体（1980-09-29）：全国人大常委会批准权与国务院公布施行权的分工；
2. 第十一条、第一条（1980-10-07）：适用单位范围、四个革命工作时期与职务/行政级别门槛（行政 18 级 / 14 级以上）、
   “年老体弱、不能坚持正常工作”条件及已退休干部改为离休；
3. 第二条：所在单位按干部管理权限报任免机关批准的程序边界；
4. 第三条、第四条：就地安置/易地安置/跨省安置的管理主体划分、两省协商、京津沪从严控制与青藏等高原地区内地干部回内地安置的规范张力；
5. 第五条第二款：因公致残饮食起居需要人扶助离休干部的护理费上限（当地普通机械行业二级工标准工资，以整数“分”表达）；
6. 第六条：经费支付渠道与跨省医疗费报销（含历史已由接受地区支付情形的医疗费未明边界）、
   易地安置补助费（150 元 / 300 元，即 15000 分 / 30000 分）及额外一次往返车船费报销对象。

## 共用口径与模型边界
- 金额统一采用整数“分”（`Nat`）；行政级别采用正整数（数值越小级别越高，`0` 视为无效并 fail-closed 否定）。
- 需外部认定的事实（工作时期、职务或行政级别、身体与工作能力、组织委派、是否已退休、是否因公致残需扶助、是否经批准等）均以
  `CnLaw.Organization.FactStatus` 三值逻辑保留 `.undetermined`，不将缺失证据强行折叠为真或假。
- 本模块不导入 `CnLawNational` 或 `CnLawNormVerify`。
-/

namespace CnLaw.Semantics.Administrative.RetiredCadres.ProvisionalRules

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 一、全国人大常委会决议本体（1980-09-29，cn_04_003） -/

@[legal_source] def resolutionSource : SourceText where
  provision := ⟨.registered "cn_04_003", "1980-09-29", ArticleId.body, "body"⟩
  quotation := "第五届全国人民代表大会常务委员会第十六次会议决定：批准《国务院关于老干部离职休养的暂行规定》，由国务院公布施行。"

/-- 决议本体明列的两类行为机关。 -/
@[legal_model, legal_non_action] inductive ResolutionOrgan where
  | npcscFifthSixteenth
  | stateCouncil
  deriving DecidableEq, Repr

/-- 决议本体明列的两类法定动作（批准 vs 公布施行）。 -/
@[legal_model, legal_action] inductive ResolutionAction where
  | approveRegulation
  | promulgateAndImplement
  deriving DecidableEq, Repr

def resolutionReading : Interpretation.Reading SourceText where
  source := resolutionSource
  methods := [.literal]
  conclusion := "第五届全国人大常委会第十六次会议作出“批准”决定，由国务院“公布施行”该暂行规定。"
  scopeNote := "仅刻画 1980-09-29 决议本体的批准与公布施行分工，不推定此后该规定是否被修订或替代。"
  externalFacts := ["实际作出批准或公布施行行为的主体身份。"]

@[legal_model] def resolutionOrgans : LegalModel (List ResolutionOrgan) :=
  ⟨resolutionReading, [.npcscFifthSixteenth, .stateCouncil]⟩

@[legal_model] def resolutionOrgansMapping : LegalModel.EnumerationMapping resolutionOrgans where
  entries := [
    ("第五届全国人民代表大会常务委员会第十六次会议", [.npcscFifthSixteenth]),
    ("国务院", [.stateCouncil])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 仅复用国务院的机关身份，公布施行的依据仍为本决议。特定届次会议保留原文指称。 -/
@[legal_model, legal_organization_use] def resolutionOrganRefs :
    OrganizationReferences resolutionOrgansMapping :=
  ⟨fun
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | .npcscFifthSixteenth => none⟩

@[legal_model] def resolutionActions : LegalModel (List ResolutionAction) :=
  ⟨resolutionReading, [.approveRegulation, .promulgateAndImplement]⟩

@[legal_model] def resolutionActionsMapping : LegalModel.EnumerationMapping resolutionActions where
  entries := [
    ("批准", [.approveRegulation]),
    ("公布施行", [.promulgateAndImplement])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 决议本体动作向跨专题共享动作词汇的适配。 -/
@[legal_model] def resolutionActionAdapter :
    LegalModel (ResolutionAction → List Action) :=
  ⟨resolutionReading, fun
    | .approveRegulation => [.decide, .approve]
    | .promulgateAndImplement => [.publish, .implement]⟩

/-- 核验决议本体中批准权与公布施行权的机关归属。 -/
@[legal_model] def resolutionAuthority (organ : ResolutionOrgan) (action : ResolutionAction) : Bool :=
  match organ, action with
  | .npcscFifthSixteenth, .approveRegulation => true
  | .stateCouncil, .promulgateAndImplement => true
  | _, _ => false

@[legal_model] def resolutionAuthorityModel :
    LegalModel (ResolutionOrgan → ResolutionAction → Bool) :=
  ⟨resolutionReading, resolutionAuthority⟩

/-- 决议本体中，批准权专属于第五届全国人大常委会第十六次会议，公布施行权专属于国务院，二者互不替代。 -/
theorem resolutionAuthority_iff (organ : ResolutionOrgan) (action : ResolutionAction) :
    resolutionAuthority organ action = true ↔
      (organ = .npcscFifthSixteenth ∧ action = .approveRegulation) ∨
      (organ = .stateCouncil ∧ action = .promulgateAndImplement) := by
  cases organ <;> cases action <;> decide

example : resolutionAuthority .npcscFifthSixteenth .approveRegulation = true ∧
    resolutionAuthority .stateCouncil .promulgateAndImplement = true ∧
    resolutionAuthority .stateCouncil .approveRegulation = false ∧
    resolutionAuthority .npcscFifthSixteenth .promulgateAndImplement = false := by decide

/-! ## 二、适用范围（第十一条）与离休条件、退休改离休（第一条） -/

@[legal_source] def art11Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 11, "1"⟩
  quotation := "第十一条　本规定自颁发之月起实行，适用于党政机关、人民团体和全民所有制企业、事业单位的干部，以及因工作需要由组织委派到集体所有制企业、事业单位工作的国家干部。过去有关规定与本规定不一致的，以本规定为准。"

@[legal_source] def art1p1Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 1, "1"⟩
  quotation := "第一条　第一、二次国内革命战争时期参加革命工作的干部，抗日战争时期参加革命工作的副县长及相当职务或行政十八级以上的干部，建国以前参加革命工作的行政公署副专员及相当职务或行政十四级以上的干部，年老体弱、不能坚持正常工作的，应当离休。"

@[legal_source] def art1p2Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 1, "2"⟩
  quotation := "已经退休的干部，符合上述规定的应当改为离休。"

/-- 第十一条明列的四类单位性质。 -/
@[legal_model, legal_non_action] inductive UnitKind where
  | partyGovOrgan
  | peoplesOrganization
  | stateOwnedUnit
  | collectiveUnit
  deriving DecidableEq, Repr

def art11Reading : Interpretation.Reading SourceText where
  source := art11Source
  methods := [.literal]
  conclusion := "党政机关、人民团体、全民所有制企事业单位干部直接落入本规定适用范围；集体所有制企事业单位人员仅在系因工作需要由组织委派的国家干部时适用。"
  scopeNote := "仅判断第十一条明文单位类别与委派国家干部条件，不替代后续单行政策对特定群体范围的调整核查。"
  supporting := [⟨resolutionSource, .relatedProvision, "经第五届全国人大常委会第十六次会议批准，由国务院公布施行。"⟩]
  externalFacts := ["所在单位性质，以及在集体所有制单位时是否属于因工作需要由组织委派的国家干部。"]

@[legal_model] def unitKinds : LegalModel (List UnitKind) :=
  ⟨art11Reading, [.partyGovOrgan, .peoplesOrganization, .stateOwnedUnit, .collectiveUnit]⟩

@[legal_model] def unitKindsMapping : LegalModel.EnumerationMapping unitKinds where
  entries := [
    ("党政机关", [.partyGovOrgan]),
    ("人民团体", [.peoplesOrganization]),
    ("全民所有制企业、事业单位", [.stateOwnedUnit]),
    ("集体所有制企业、事业单位", [.collectiveUnit])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第十一条：判断单位类别及（若为集体所有制单位）组织委派国家干部条件是否满足。 -/
@[legal_model] def unitCovered (unit : UnitKind) (assignedStateCadre : FactStatus) : FactStatus :=
  match unit with
  | .partyGovOrgan | .peoplesOrganization | .stateOwnedUnit => .established
  | .collectiveUnit => assignedStateCadre

@[legal_model] def unitCoveredModel : LegalModel (UnitKind → FactStatus → FactStatus) :=
  ⟨art11Reading, unitCovered⟩

/-- 第一条第一款涉及的参加革命工作时期；`postFounding` 为范围外对照状态。 -/
@[legal_model, legal_non_action] inductive RevolutionaryPeriod where
  | firstSecondCivilWar
  | antiJapaneseWar
  | preFoundingPostAntiJapanese
  | postFounding
  deriving DecidableEq, Repr

attribute [legal_auxiliary "建国后参加革命工作属于第一条第一款范围外对照情形，不在原文明列时期内"] RevolutionaryPeriod.postFounding

/-- 第一条第一款明列的职务门槛；`otherPosition` 为无对应职务的对照状态。 -/
@[legal_model, legal_non_action] inductive PositionRank where
  | deputyCountyOrEquivalent
  | deputyCommissionerOrEquivalent
  | otherPosition
  deriving DecidableEq, Repr

attribute [legal_auxiliary "不具副县长或行政公署副专员及相当职务的对照状态，用于检验仅凭行政级别或无职务时的边界"] PositionRank.otherPosition

def art1p1Reading : Interpretation.Reading SourceText where
  source := art1p1Source
  methods := [.literal, .systematic]
  conclusion := "第一、二次国内革命战争时期参加革命工作无职务/级别门槛；抗日战争时期须副县长及相当职务或行政18级以上（1≤级≤18）；建国以前（抗战后）须行政公署副专员及相当职务或行政14级以上（1≤级≤14）；均须同时具备年老体弱、不能坚持正常工作且落入第十一条单位范围。"
  scopeNote := "行政级别按我国旧行政级序数越小级别越高解释，且“以上”包含本数（18级、14级）；抗日战争时期参加革命工作同时属于“建国以前”，故具副专员及相当职务者亦满足本款条件。本模型不自行认定“相当职务”的实务比照标准。"
  supporting := [
    ⟨art11Source, .relatedProvision, "第十一条界定本规定适用的单位与干部范围。"⟩,
    ⟨resolutionSource, .relatedProvision, "全国人大常委会 1980-09-29 批准本规定。"⟩
  ]
  assumptions := ["行政级别以正整数表示，1 为最高级，0 视为无效输入并 fail-closed 否定。"]
  externalFacts := ["参加革命工作时期、是否具相当职务、核定行政级别、是否年老体弱不能坚持正常工作。"]

@[legal_model] def listedPeriods : LegalModel (List RevolutionaryPeriod) :=
  ⟨art1p1Reading, [.firstSecondCivilWar, .antiJapaneseWar, .preFoundingPostAntiJapanese]⟩

@[legal_model] def listedPeriodsMapping : LegalModel.EnumerationMapping listedPeriods where
  entries := [
    ("第一、二次国内革命战争时期", [.firstSecondCivilWar]),
    ("抗日战争时期", [.antiJapaneseWar]),
    ("建国以前", [.preFoundingPostAntiJapanese])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def listedPositions : LegalModel (List PositionRank) :=
  ⟨art1p1Reading, [.deputyCountyOrEquivalent, .deputyCommissionerOrEquivalent]⟩

@[legal_model] def listedPositionsMapping : LegalModel.EnumerationMapping listedPositions where
  entries := [
    ("副县长及相当职务", [.deputyCountyOrEquivalent]),
    ("行政公署副专员及相当职务", [.deputyCommissionerOrEquivalent])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 行政级别是否达到“第 `threshold` 级以上”（正整数且 `1 ≤ g ≤ threshold`）；`0` 拒绝，`none` 保持待定。 -/
@[legal_model] def meetsAdminGradeAtLeast (threshold : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some 0 => .negated
  | some g => FactStatus.ofBool (g ≤ threshold)

/-- 第一条第一款：参加革命工作时期与职务/行政级别门槛的综合判定。 -/
@[legal_model] def meetsPeriodAndRank (period : RevolutionaryPeriod)
    (pos : Option PositionRank) (adminGrade : Option Nat) : FactStatus :=
  match period with
  | .firstSecondCivilWar => .established
  | .antiJapaneseWar =>
      let posOk : FactStatus := match pos with
        | some .deputyCountyOrEquivalent => .established
        | some .deputyCommissionerOrEquivalent => .established
        | some .otherPosition => .negated
        | none => .undetermined
      posOk.or (meetsAdminGradeAtLeast 18 adminGrade)
  | .preFoundingPostAntiJapanese =>
      let posOk : FactStatus := match pos with
        | some .deputyCommissionerOrEquivalent => .established
        | some .deputyCountyOrEquivalent => .negated
        | some .otherPosition => .negated
        | none => .undetermined
      posOk.or (meetsAdminGradeAtLeast 14 adminGrade)
  | .postFounding => .negated

/-- 结合第十一条适用范围与第一条第一款全部实体条件，判定是否满足“应当离休”。 -/
@[legal_model] def shouldLixiu (unit : UnitKind) (assignedStateCadre : FactStatus)
    (period : RevolutionaryPeriod) (pos : Option PositionRank) (adminGrade : Option Nat)
    (agedWeakUnableToWork : FactStatus) : FactStatus :=
  (unitCovered unit assignedStateCadre).and
    ((meetsPeriodAndRank period pos adminGrade).and agedWeakUnableToWork)

@[legal_model] def meetsPeriodAndRankModel :
    LegalModel (RevolutionaryPeriod → Option PositionRank → Option Nat → FactStatus) :=
  ⟨art1p1Reading, meetsPeriodAndRank⟩

@[legal_model] def shouldLixiuModel :
    LegalModel (UnitKind → FactStatus → RevolutionaryPeriod → Option PositionRank → Option Nat → FactStatus → FactStatus) :=
  ⟨art1p1Reading, shouldLixiu⟩

def art1p2Reading : Interpretation.Reading SourceText where
  source := art1p2Source
  methods := [.literal, .systematic]
  conclusion := "已经退休的干部，若同时符合第一条第一款及第十一条的实体条件，应当改为离休。"
  scopeNote := "对于已经退休的干部，“符合上述规定”是否自动视为已满足“年老体弱、不能坚持正常工作”抑或仍须逐项核定，正文未明文拆分，本模型保留该输入位以供法学复核，不静默省略。"
  supporting := [
    ⟨art1p1Source, .relatedProvision, "第一条第一款列明革命工作时期、职务或行政级别及身体工作能力条件。"⟩,
    ⟨art11Source, .relatedProvision, "第十一条界定本规定适用的单位与干部范围。"⟩
  ]
  externalFacts := ["干部是否已经办理退休手续，以及是否符合第一条第一款与第十一条条件。"]

/-- 第一条第二款：已经退休干部改为离休的条件判定。 -/
@[legal_model] def shouldConvertRetiredToLixiu (alreadyRetired : FactStatus)
    (unit : UnitKind) (assignedStateCadre : FactStatus)
    (period : RevolutionaryPeriod) (pos : Option PositionRank) (adminGrade : Option Nat)
    (agedWeakUnableToWork : FactStatus) : FactStatus :=
  alreadyRetired.and (shouldLixiu unit assignedStateCadre period pos adminGrade agedWeakUnableToWork)

@[legal_model] def shouldConvertRetiredToLixiuModel :
    LegalModel (FactStatus → UnitKind → FactStatus → RevolutionaryPeriod → Option PositionRank → Option Nat → FactStatus → FactStatus) :=
  ⟨art1p2Reading, shouldConvertRetiredToLixiu⟩

/-- 第十一条单位覆盖边界：前三类单位恒覆盖，集体所有制单位严格取决于组织委派国家干部事实状态。 -/
theorem unitCovered_collective_iff (assigned : FactStatus) :
    unitCovered .collectiveUnit assigned = assigned ∧
    unitCovered .partyGovOrgan assigned = .established ∧
    unitCovered .peoplesOrganization assigned = .established ∧
    unitCovered .stateOwnedUnit assigned = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第一条第一款行政级别与时期门槛的精确边界定理：
一、二次国内革命战争时期无级别门槛；建国后恒不满足；
抗战时期无对应职务时恰在 `1 ≤ g ≤ 18` 成立；建国前（抗战后）无对应职务时恰在 `1 ≤ g ≤ 14` 成立。 -/
theorem meetsPeriodAndRank_grade_boundaries (g : Nat) :
    meetsPeriodAndRank .firstSecondCivilWar (some .otherPosition) (some g) = .established ∧
    meetsPeriodAndRank .postFounding (some .deputyCommissionerOrEquivalent) (some 1) = .negated ∧
    (meetsPeriodAndRank .antiJapaneseWar (some .otherPosition) (some g) = .established ↔ 1 ≤ g ∧ g ≤ 18) ∧
    (meetsPeriodAndRank .preFoundingPostAntiJapanese (some .otherPosition) (some g) = .established ↔ 1 ≤ g ∧ g ≤ 14) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · cases g with
    | zero => simp [meetsPeriodAndRank, meetsAdminGradeAtLeast, FactStatus.or]
    | succ k =>
      by_cases h : k + 1 ≤ 18 <;>
        simp [meetsPeriodAndRank, meetsAdminGradeAtLeast, FactStatus.ofBool, FactStatus.or, h]
  · cases g with
    | zero => simp [meetsPeriodAndRank, meetsAdminGradeAtLeast, FactStatus.or]
    | succ k =>
      by_cases h : k + 1 ≤ 14 <;>
        simp [meetsPeriodAndRank, meetsAdminGradeAtLeast, FactStatus.ofBool, FactStatus.or, h]

/-- 强 Kleene 逻辑下“应当离休”成立的充要条件：单位覆盖、时期与职务/级别、年老体弱不能坚持正常工作三项均须为 `.established`。 -/
theorem shouldLixiu_established_iff (unit : UnitKind) (assigned : FactStatus)
    (period : RevolutionaryPeriod) (pos : Option PositionRank) (adminGrade : Option Nat)
    (agedWeak : FactStatus) :
    shouldLixiu unit assigned period pos adminGrade agedWeak = .established ↔
      unitCovered unit assigned = .established ∧
      meetsPeriodAndRank period pos adminGrade = .established ∧
      agedWeak = .established := by
  unfold shouldLixiu
  cases unitCovered unit assigned <;>
    cases meetsPeriodAndRank period pos adminGrade <;>
    cases agedWeak <;>
    simp [FactStatus.and]

/-- 已退休干部“应当改为离休”成立的充要条件：已退休且满足 `shouldLixiu`。 -/
theorem shouldConvertRetiredToLixiu_established_iff (retired : FactStatus)
    (unit : UnitKind) (assigned : FactStatus) (period : RevolutionaryPeriod)
    (pos : Option PositionRank) (adminGrade : Option Nat) (agedWeak : FactStatus) :
    shouldConvertRetiredToLixiu retired unit assigned period pos adminGrade agedWeak = .established ↔
      retired = .established ∧
      shouldLixiu unit assigned period pos adminGrade agedWeak = .established := by
  unfold shouldConvertRetiredToLixiu
  cases retired <;> cases shouldLixiu unit assigned period pos adminGrade agedWeak <;> simp [FactStatus.and]

-- 回归：临界行政级别 18 vs 19、14 vs 15、无效 0 级、身体条件缺失、集体所有制未委派、已退休改离休。
example : meetsPeriodAndRank .antiJapaneseWar (some .otherPosition) (some 18) = .established ∧
    meetsPeriodAndRank .antiJapaneseWar (some .otherPosition) (some 19) = .negated ∧
    meetsPeriodAndRank .antiJapaneseWar (some .otherPosition) (some 0) = .negated := by decide

example : meetsPeriodAndRank .preFoundingPostAntiJapanese (some .otherPosition) (some 14) = .established ∧
    meetsPeriodAndRank .preFoundingPostAntiJapanese (some .otherPosition) (some 15) = .negated ∧
    meetsPeriodAndRank .preFoundingPostAntiJapanese (some .deputyCountyOrEquivalent) (some 15) = .negated := by decide

example : shouldLixiu .collectiveUnit .negated .firstSecondCivilWar (some .otherPosition) none .established = .negated ∧
    shouldLixiu .collectiveUnit .established .firstSecondCivilWar (some .otherPosition) none .established = .established ∧
    shouldLixiu .partyGovOrgan .negated .firstSecondCivilWar (some .otherPosition) none .undetermined = .undetermined := by decide

example : shouldConvertRetiredToLixiu .established .stateOwnedUnit .negated .antiJapaneseWar (some .deputyCountyOrEquivalent) none .established = .established ∧
    shouldConvertRetiredToLixiu .negated .stateOwnedUnit .negated .antiJapaneseWar (some .deputyCountyOrEquivalent) none .established = .negated := by decide

/-- 第一条第一款：无论门槛为何，未核定行政级别时，级别条件均待定。 -/
theorem meetsAdminGradeAtLeast_none (threshold : Nat) :
    meetsAdminGradeAtLeast threshold none = .undetermined := by
  rfl

/-- 第一条第一款：两档均可凭相应职务达标。级别缺失时，职务不达标或未核定均待定。 -/
theorem meetsPeriodAndRank_missing_grade (pos : Option PositionRank) :
    meetsPeriodAndRank .antiJapaneseWar pos none =
      (match pos with
       | some .deputyCountyOrEquivalent | some .deputyCommissionerOrEquivalent => .established
       | _ => .undetermined) ∧
    meetsPeriodAndRank .preFoundingPostAntiJapanese pos none =
      (if pos = some .deputyCommissionerOrEquivalent then .established else .undetermined) := by
  cases pos with
  | none => decide
  | some rank => cases rank <;> decide

-- 单位和身体条件均成立时，时期与职务/级别的待定结果传递至“应当离休”。
example : meetsPeriodAndRank .antiJapaneseWar (some .otherPosition) none =
    .undetermined := by decide

example : shouldLixiu .partyGovOrgan .negated .antiJapaneseWar
    (some .otherPosition) none .established = .undetermined := by decide

example : shouldLixiu .partyGovOrgan .negated .preFoundingPostAntiJapanese
    (some .deputyCountyOrEquivalent) none .established = .undetermined := by decide

/-! ## 三、离休审批程序（第二条） -/

@[legal_source] def art2Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 2, "1"⟩
  quotation := "第二条　干部离休，由所在单位按照干部管理权限，报任免机关批准。"

def art2Reading : Interpretation.Reading SourceText where
  source := art2Source
  methods := [.literal]
  conclusion := "干部离休须同时完成所在单位按干部管理权限呈报以及任免机关批准两项程序要件。"
  scopeNote := "仅建模审批程序双要件，不替代对具体干部管理权限归属与任免机关层级的外部核定。"
  externalFacts := ["所在单位是否按干部管理权限呈报，以及任免机关是否已作出批准。"]

/-- 第二条：离休审批双要件（所在单位按权限呈报 ∧ 任免机关批准）。 -/
@[legal_model] def lixiuApprovalSatisfied
    (submittedByUnitWithinAuthority approvedByAppointingOrgan : FactStatus) : FactStatus :=
  submittedByUnitWithinAuthority.and approvedByAppointingOrgan

@[legal_model] def lixiuApprovalModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨art2Reading, lixiuApprovalSatisfied⟩

/-- 第二条程序边界：呈报与任免机关批准缺一不可；任一否定即不成立，任一未核定（且另一未否定）则保持待定。 -/
theorem lixiuApprovalSatisfied_iff (submitted approved : FactStatus) :
    lixiuApprovalSatisfied submitted approved = .established ↔
      submitted = .established ∧ approved = .established := by
  unfold lixiuApprovalSatisfied
  cases submitted <;> cases approved <;> simp [FactStatus.and]

example : lixiuApprovalSatisfied .established .negated = .negated ∧
    lixiuApprovalSatisfied .established .undetermined = .undetermined ∧
    lixiuApprovalSatisfied .established .established = .established := by decide

/-! ## 四、安置方式、管理主体与高原回内地/京津沪规范张力（第三条、第四条） -/

@[legal_source] def art3p1Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 3, "1"⟩
  quotation := "第三条　离休干部一般可就地分散安置，也可在本人原籍或配偶所在地安置。国家鼓励离休干部到农村或中小城镇安家落户。"

@[legal_source] def art3p2Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 3, "2"⟩
  quotation := "跨省安置的，由两省协商解决。对要求到北京、天津、上海安置的，要从严控制。在青藏等高原地区工作的内地干部离休后要求回内地安置的，有关省、自治区、直辖市应当予以安置。"

@[legal_source] def art4Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 4, "1"⟩
  quotation := "第四条　对离休干部的管理，就地安置的，由原单位负责；易地安置的(包括军队已转地方的)，由接受地区的干部、人事部门负责，必要时可建立小型干部休养所。"

/-- 第三条、第四条区分的三类安置模式（就地安置、省内易地安置、跨省安置）。 -/
@[legal_model, legal_non_action] inductive PlacementMode where
  | localPlacement
  | inProvinceRelocation
  | crossProvinceRelocation
  deriving DecidableEq, Repr

/-- 第三条第二款第二句明列从严控制的三个直辖市。 -/
@[legal_model, legal_non_action] inductive RestrictedMunicipality where
  | beijing
  | tianjin
  | shanghai
  deriving DecidableEq, Repr

/-- 第四条明列的两类离休干部管理责任主体。 -/
@[legal_model, legal_non_action] inductive ManagementBody where
  | originalUnit
  | receivingPersonnelDept
  deriving DecidableEq, Repr

def art4Reading : Interpretation.Reading SourceText where
  source := art4Source
  methods := [.literal, .systematic]
  conclusion := "就地安置由原单位负责管理；易地安置（含省内易地与跨省安置，亦包括军队已转地方的）由接受地区的干部、人事部门负责管理。"
  scopeNote := "仅划分第四条管理责任主体，不涉及小型干部休养所设立条件及军队转地方的外部身份认定。"
  supporting := [
    ⟨art3p2Source, .relatedProvision, "第三条第二款另行规定跨省安置由两省协商解决。"⟩,
    ⟨art3p1Source, .relatedProvision, "第三条第一款区分就地分散安置与本人原籍、配偶所在地等安置方式。"⟩
  ]
  externalFacts := ["实际安置模式属于就地安置、省内易地安置还是跨省安置。"]

@[legal_model] def placementModes : LegalModel (List PlacementMode) :=
  ⟨art4Reading, [.localPlacement, .inProvinceRelocation, .crossProvinceRelocation]⟩

@[legal_model] def placementModesMapping : LegalModel.EnumerationMapping placementModes where
  entries := [
    ("就地安置", [.localPlacement]),
    ("易地安置", [.inProvinceRelocation]),
    ("跨省安置", [.crossProvinceRelocation])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def managementBodies : LegalModel (List ManagementBody) :=
  ⟨art4Reading, [.originalUnit, .receivingPersonnelDept]⟩

@[legal_model] def managementBodiesMapping : LegalModel.EnumerationMapping managementBodies where
  entries := [
    ("原单位", [.originalUnit]),
    ("接受地区的干部、人事部门", [.receivingPersonnelDept])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第四条：按安置模式确定离休干部管理主体。 -/
@[legal_model] def managementBody : PlacementMode → ManagementBody
  | .localPlacement => .originalUnit
  | .inProvinceRelocation | .crossProvinceRelocation => .receivingPersonnelDept

@[legal_model] def managementBodyModel : LegalModel (PlacementMode → ManagementBody) :=
  ⟨art4Reading, managementBody⟩

def art3p2Reading : Interpretation.Reading SourceText where
  source := art3p2Source
  methods := [.literal]
  conclusion := "跨省安置须两省协商；要求到北京、天津、上海安置的须从严控制；在青藏等高原地区工作的内地干部离休后要求回内地安置的，有关省、自治区、直辖市应当予以安置。"
  scopeNote := "原文未明示“青藏等高原地区内地干部要求回京、津、沪三直辖市安置”时从严控制句与应当予以安置句的优先顺位；本模型并行呈现两项规范触发而不擅自预设一方优位。"
  externalFacts := ["安置是否跨省、拟安置地是否为京津沪之一、是否属于在青藏等高原地区工作的内地干部要求回内地安置。"]

@[legal_model] def restrictedMunicipalities : LegalModel (List RestrictedMunicipality) :=
  ⟨art3p2Reading, [.beijing, .tianjin, .shanghai]⟩

@[legal_model] def restrictedMunicipalitiesMapping :
    LegalModel.EnumerationMapping restrictedMunicipalities where
  entries := [
    ("北京", [.beijing]),
    ("天津", [.tianjin]),
    ("上海", [.shanghai])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第三条第二款第一句：是否触发两省协商解决机制。 -/
@[legal_model] def requiresTwoProvinceConsultation (mode : PlacementMode) : Bool :=
  mode == .crossProvinceRelocation

/-- 第三条第二款第二句：拟安置地为北京、天津或上海时触发“从严控制”。 -/
@[legal_model] def strictControlApplies (dest : Option RestrictedMunicipality) : Bool :=
  dest.isSome

/-- 第三条第二款第三句：在青藏等高原地区工作的内地干部要求回内地安置时，有关省、自治区、直辖市触发“应当予以安置”。 -/
@[legal_model] def plateauInlandReturnMandatory (plateauInlandCadreRequest : FactStatus) : FactStatus :=
  plateauInlandCadreRequest

@[legal_model] def twoProvinceConsultationModel : LegalModel (PlacementMode → Bool) :=
  ⟨art3p2Reading, requiresTwoProvinceConsultation⟩

@[legal_model] def strictControlModel : LegalModel (Option RestrictedMunicipality → Bool) :=
  ⟨art3p2Reading, strictControlApplies⟩

@[legal_model] def plateauReturnModel : LegalModel (FactStatus → FactStatus) :=
  ⟨art3p2Reading, plateauInlandReturnMandatory⟩

/-- 第四条管理主体划分：仅就地安置归原单位，易地（省内与跨省）均归接受地区的干部、人事部门。 -/
theorem managementBody_iff (mode : PlacementMode) :
    (managementBody mode = .originalUnit ↔ mode = .localPlacement) ∧
    (managementBody mode = .receivingPersonnelDept ↔
      mode = .inProvinceRelocation ∨ mode = .crossProvinceRelocation) := by
  cases mode <;> decide

/-- 第三条第二款反隐藏冲突/规范张力定理：
当在青藏等高原地区工作的内地干部离休后要求回内地直辖市（北京、天津或上海）安置时，
第二句“从严控制”与第三句“有关省、自治区、直辖市应当予以安置”同时触发，原文未规定优位规则。 -/
theorem plateau_return_to_municipality_tension (m : RestrictedMunicipality) :
    strictControlApplies (some m) = true ∧
    plateauInlandReturnMandatory .established = .established := by
  exact ⟨rfl, rfl⟩

example : requiresTwoProvinceConsultation .crossProvinceRelocation = true ∧
    requiresTwoProvinceConsultation .inProvinceRelocation = false ∧
    strictControlApplies none = false := by decide

/-! ## 五、因公致残护理费上限（第五条第二款） -/

@[legal_source] def art5p2Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 5, "2"⟩
  quotation := "因公致残饮食起居需要人扶助的离休干部，一般可发给不超过当地普通机械行业二级工标准工资的护理费。由于瘫痪等原因，生活长期完全不能自理的，可酌情发给护理费。需要购置病残工具而本人有困难的，可酌情补助。"

def art5p2Reading : Interpretation.Reading SourceText where
  source := art5p2Source
  methods := [.literal]
  conclusion := "因公致残饮食起居需要人扶助的离休干部，其护理费一般上限为当地普通机械行业二级工标准工资（含等额）；非因公瘫痪等长期完全不能自理情形仅规定“可酌情发给”，正文未写明同一数值封顶。"
  scopeNote := "仅校验因公致残需扶助情形的“不超过”数额上限；“一般可发给”中的例外突破及瘫痪情形的酌情幅度均须外部裁量核定。"
  assumptions := ["金额以整数“分”表示；当地普通机械行业二级工标准工资未核定（为 0 分）时返回待定。"]
  externalFacts := ["是否因公致残且饮食起居需要人扶助、当地普通机械行业二级工标准工资数额。"]

/-- 第五条第二款第一句：因公致残需扶助离休干部的护理费是否处于法定一般上限内（单位：分）。 -/
@[legal_model] def workInjuryNursingFeeWithinCap
    (workInjuryNeedsAssistance : FactStatus)
    (localGrade2MachineryWageFen proposedFeeFen : Nat) : FactStatus :=
  if localGrade2MachineryWageFen = 0 then .undetermined
  else workInjuryNeedsAssistance.and (FactStatus.ofBool (proposedFeeFen ≤ localGrade2MachineryWageFen))

@[legal_model] def workInjuryNursingFeeModel :
    LegalModel (FactStatus → Nat → Nat → FactStatus) :=
  ⟨art5p2Reading, workInjuryNursingFeeWithinCap⟩

/-- 护理费上限精确边界定理：基准工资为正且满足因公致残需扶助时，拟发护理费恰在 `proposed ≤ cap` 内成立，超 1 分即否定。 -/
theorem workInjuryNursingFeeWithinCap_iff (workInjuryNeedsAssistance : FactStatus)
    (capFen proposedFen : Nat) :
    workInjuryNursingFeeWithinCap workInjuryNeedsAssistance capFen proposedFen = .established ↔
      capFen > 0 ∧ workInjuryNeedsAssistance = .established ∧ proposedFen ≤ capFen := by
  unfold workInjuryNursingFeeWithinCap
  by_cases h0 : capFen = 0
  · subst h0; simp
  · have hpos : capFen > 0 := Nat.pos_of_ne_zero h0
    by_cases hle : proposedFen ≤ capFen
    · cases workInjuryNeedsAssistance <;> simp [h0, hpos, hle, FactStatus.ofBool, FactStatus.and]
    · cases workInjuryNeedsAssistance <;> simp [h0, hpos, hle, FactStatus.ofBool, FactStatus.and]

example : workInjuryNursingFeeWithinCap .established 4200 4200 = .established ∧
    workInjuryNursingFeeWithinCap .established 4200 4201 = .negated ∧
    workInjuryNursingFeeWithinCap .established 0 0 = .undetermined ∧
    workInjuryNursingFeeWithinCap .negated 4200 3000 = .negated := by decide

/-! ## 六、经费渠道、易地安置补助费与探亲往返车船费（第六条） -/

@[legal_source] def art6p1Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 6, "1"⟩
  quotation := "第六条　离休干部单列编制。离休干部需要的各项经费，由原单位支付。跨省安置的，由原单位拨交接受地区的干部、人事部门掌握支付，医疗费用由原单位负责报销；过去已由接受地区负责支付的，应当由接受地区干部、人事部门列预算支付。"

@[legal_source] def art6p2Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 6, "2"⟩
  quotation := "离休干部易地安置的，由原工作单位一次发给安置补助费一百五十元，安置到农村生产队的，发给三百元。离休干部本人及其供养的直系亲属，前往安置地点的车船费、旅馆费、行李搬运费和途中伙食补助费，都按在职干部差旅费的规定报销。"

@[legal_source] def art6p3Source : SourceText where
  provision := ⟨.pending "sc_1980_retired_cadres_provisional" "国务院关于老干部离职休养的暂行规定", "1980-10-07", 6, "3"⟩
  quotation := "干部离休后，继续享受国家规定的探亲待遇，另外本人可报销一次探视父母、子女或回原籍的往返车船费。"

/-- 第六条第一款明列的三类常规经费支付渠道。 -/
@[legal_model, legal_non_action] inductive FundingChannel where
  | originalUnitDirect
  | originalUnitTransferredToReceiving
  | receivingDeptBudget
  deriving DecidableEq, Repr

def art6p1Reading : Interpretation.Reading SourceText where
  source := art6p1Source
  methods := [.literal]
  conclusion := "一般各项经费由原单位支付；跨省安置由原单位拨交接受地区干部、人事部门掌握支付，而医疗费用仍由原单位负责报销；过去已由接受地区负责支付的，由接受地区干部、人事部门列预算支付。"
  scopeNote := "对于“过去已由接受地区负责支付的”历史例外情形，条文未明言医疗费用是否一并由接受地区列预算支付抑或仍由原单位报销，故医疗费归属在该分支返回 .undetermined 供法学复核。"
  externalFacts := ["是否跨省安置，以及是否属于过去已由接受地区负责支付的历史情形。"]

@[legal_model] def fundingChannels : LegalModel (List FundingChannel) :=
  ⟨art6p1Reading, [.originalUnitDirect, .originalUnitTransferredToReceiving, .receivingDeptBudget]⟩

@[legal_model] def fundingChannelsMapping : LegalModel.EnumerationMapping fundingChannels where
  entries := [
    ("由原单位支付", [.originalUnitDirect]),
    ("由原单位拨交接受地区的干部、人事部门掌握支付", [.originalUnitTransferredToReceiving]),
    ("由接受地区干部、人事部门列预算支付", [.receivingDeptBudget])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第六条第一款：一般经费支付渠道判定。 -/
@[legal_model] def generalFundingChannel (mode : PlacementMode)
    (historicallyPaidByReceiving : Bool) : FundingChannel :=
  if historicallyPaidByReceiving then .receivingDeptBudget
  else match mode with
    | .crossProvinceRelocation => .originalUnitTransferredToReceiving
    | .localPlacement | .inProvinceRelocation => .originalUnitDirect

/-- 第六条第一款：医疗费用是否明确由原单位负责报销（历史已由接受地区支付情形保留待定）。 -/
@[legal_model] def medicalReimbursedByOriginalUnit (mode : PlacementMode)
    (historicallyPaidByReceiving : Bool) : FactStatus :=
  if historicallyPaidByReceiving then .undetermined
  else match mode with
    | .localPlacement | .inProvinceRelocation | .crossProvinceRelocation => .established

@[legal_model] def generalFundingChannelModel : LegalModel (PlacementMode → Bool → FundingChannel) :=
  ⟨art6p1Reading, generalFundingChannel⟩

@[legal_model] def medicalReimbursementModel : LegalModel (PlacementMode → Bool → FactStatus) :=
  ⟨art6p1Reading, medicalReimbursedByOriginalUnit⟩

/-- 第六条第二款：易地安置目的地是否属于“农村生产队”。 -/
@[legal_model, legal_non_action] inductive RelocationDestination where
  | ruralProductionTeam
  | generalRelocationArea
  deriving DecidableEq, Repr

attribute [legal_auxiliary "易地安置至非农村生产队的一般地区，对应一百五十元基础档次"] RelocationDestination.generalRelocationArea

def art6p2Reading : Interpretation.Reading SourceText where
  source := art6p2Source
  methods := [.literal]
  conclusion := "易地安置由原工作单位一次发给安置补助费 150 元（15000 分），安置到农村生产队的发给 300 元（30000 分）；就地安置不触发该项易地安置补助费（0 分）。"
  scopeNote := "仅计算一次性安置补助费精确数额（单位：分）；前往安置地点的车船费、旅馆费、行李搬运费与途中伙食补助费须另按当时在职干部差旅费标准核定。"
  assumptions := ["金额以整数“分”计：150 元 = 15000 分，300 元 = 30000 分。"]
  externalFacts := ["是否属于易地安置，以及安置地点是否属于农村生产队。"]

@[legal_model] def relocationDestinations : LegalModel (List RelocationDestination) :=
  ⟨art6p2Reading, [.ruralProductionTeam]⟩

@[legal_model] def relocationDestinationsMapping :
    LegalModel.EnumerationMapping relocationDestinations where
  entries := [("农村生产队", [.ruralProductionTeam])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第六条第二款：一次性易地安置补助费（单位：分）。 -/
@[legal_model] def resettlementAllowanceFen (mode : PlacementMode)
    (dest : RelocationDestination) : Nat :=
  match mode, dest with
  | .localPlacement, _ => 0
  | .inProvinceRelocation, .generalRelocationArea => 15000
  | .crossProvinceRelocation, .generalRelocationArea => 15000
  | .inProvinceRelocation, .ruralProductionTeam => 30000
  | .crossProvinceRelocation, .ruralProductionTeam => 30000

@[legal_model] def resettlementAllowanceModel :
    LegalModel (PlacementMode → RelocationDestination → Nat) :=
  ⟨art6p2Reading, resettlementAllowanceFen⟩

/-- 第六条第三款明列的额外一次本人往返车船费报销对象。 -/
@[legal_model, legal_non_action] inductive ExtraTripTarget where
  | parents
  | children
  | nativePlace
  deriving DecidableEq, Repr

def art6p3Reading : Interpretation.Reading SourceText where
  source := art6p3Source
  methods := [.literal]
  conclusion := "离休干部除继续享受国家规定的探亲待遇外，本人还可另行报销一次探视父母、子女或回原籍的往返车船费。"
  scopeNote := "仅限定本人额外一次报销的三类法定对象，不扩大至陪同家属或多次报销。"
  externalFacts := ["行程是否属于本人额外一次探视父母、子女或回原籍。"]

@[legal_model] def extraTripTargets : LegalModel (List ExtraTripTarget) :=
  ⟨art6p3Reading, [.parents, .children, .nativePlace]⟩

@[legal_model] def extraTripTargetsMapping : LegalModel.EnumerationMapping extraTripTargets where
  entries := [
    ("父母", [.parents]),
    ("子女", [.children]),
    ("原籍", [.nativePlace])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第六条第一款经费与医疗费渠道全称刻画：
非历史情形下跨省安置实行“常规经费拨交接受地区、医疗费仍由原单位报销”的分离格局；
历史已由接受地区支付情形下常规经费列接受地区预算，医疗费归属保持 `.undetermined`。 -/
theorem funding_and_medical_channel_spec (mode : PlacementMode) :
    generalFundingChannel mode true = .receivingDeptBudget ∧
    medicalReimbursedByOriginalUnit mode true = .undetermined ∧
    medicalReimbursedByOriginalUnit mode false = .established ∧
    (generalFundingChannel mode false = .originalUnitTransferredToReceiving ↔
      mode = .crossProvinceRelocation) := by
  cases mode <;> decide

/-- 第六条第二款易地安置补助费精确刻画：
就地安置恒为 0 分；易地安置一般地区为 15000 分，农村生产队为 30000 分（恰好 2 倍、差额 15000 分）。 -/
theorem resettlementAllowanceFen_spec (mode : PlacementMode) (dest : RelocationDestination) :
    (resettlementAllowanceFen mode dest = 0 ↔ mode = .localPlacement) ∧
    (mode ≠ .localPlacement →
      resettlementAllowanceFen mode .ruralProductionTeam =
        2 * resettlementAllowanceFen mode .generalRelocationArea ∧
      resettlementAllowanceFen mode .generalRelocationArea = 15000 ∧
      resettlementAllowanceFen mode .ruralProductionTeam = 30000) := by
  cases mode <;> cases dest <;> decide

example : resettlementAllowanceFen .localPlacement .ruralProductionTeam = 0 ∧
    resettlementAllowanceFen .inProvinceRelocation .generalRelocationArea = 15000 ∧
    resettlementAllowanceFen .crossProvinceRelocation .ruralProductionTeam = 30000 := by decide

end CnLaw.Semantics.Administrative.RetiredCadres.ProvisionalRules

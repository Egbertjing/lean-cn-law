import CnLaw.Kernel.Organization
import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence

/-!
# CnLaw.Generated.CrossLevelCascadeAudit — 全国性法律 ↔ 行政法规 ↔ 司法解释三层联动内核证书

镜像锚点：`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` · 基准日：`2026-12-12`
汇总三层固定基线产出（全国 300 部现行法律、584 部现行国务院行政法规、727 件两高司法解释目录中沿用 `#1769`
冻结覆盖表筛出的 576 件待核集合），在零 `sorry`、零自定义 `axiom`、零 `native_decide` 纯内核内证成：
1. 三层 786 项跨层级联动清单的七类分区、层级、废止锚点、来源效力纠偏与部门分册对账守恒；
2. 来源效力纠偏后全量 90 项废止级联见证、50 项款项断链见证、35 项给定期限输入算术不等式见证，
   以及 8 项已知已废止历史司法解释引用（逐项证成 `sourceRepealedOn < referenceDay`）；
3. `CnLaw.Kernel.Organization` 通用失效机关拒权定理及 2018/2023 国务院机构改革受控档案切换边界证明；
4. `CnLaw.Kernel.InterpretiveAuthority` 通用过期/废止司法解释零拘束力定理及《法释〔2025〕5号》废止边界证明。
证据边界声明：
- 576 件司法解释系冻结镜像筛选待核集合，非官本全量现行有效证明（阶段四已识别并单列 5 件已废止解释，未穷尽其余 571 件）；
- 35 项期限见证仅证成给定数值输入下的算术不等式与差值宽度（《行政诉讼法》第46条法定为六个月，180 日为保守算术下界），
  不验证行政法规条文句法结构、复议/直接起诉并列修饰对象或特别法例外；
- 机构改革受控档案以正式挂牌/切换日作模型边界，不否定国发〔2018〕17号等改革决定中的职责过渡衔接规则。
请勿手工修改；重生成运行 `python scripts/cross_level_cascade_audit.py --write`。
-/

namespace CnLaw.Generated.CrossLevelCascadeAudit

open CnLaw.Interpretation
open CnLaw.InterpretiveAuthority
open CnLaw.Organization
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence

def asOfDay : Nat := 20261212
def pinnedMirrorCommit : String := "8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f"

def totalCascadeItems : Nat := 786
def repealCascadeCount : Nat := 90
def amendmentDanglingCount : Nat := 50
def periodLimitationClashCount : Nat := 35
def staleInstitutionCount : Nat := 544
def crossTierDefinitionCount : Nat := 54
def repealedSourceHistoricalCount : Nat := 8
def frozenBaselineStatusLagCount : Nat := 5

def rawRepealCascadeCount : Nat := 97
def reclassifiedRepealSourceCount : Nat := 7
def rawDanglingRefCount : Nat := 51
def reclassifiedDanglingSourceCount : Nat := 1

def tierNationalCount : Nat := 136
def tierAdminRegCount : Nat := 569
def tierJudicialInterpCount : Nat := 81

def anchorEcoCode2026Count : Nat := 50
def anchorCivilCode2021Count : Nat := 25
def anchorSupervision2018Count : Nat := 5
def anchorBusinessTax2017Count : Nat := 1
def anchorFemaleLabor2012Count : Nat := 1
def anchorPublicSecurity2006Count : Nat := 8

def enactingAdminRepealedCount : Nat := 12
def enactingJiAdjustedCount : Nat := 3
def enactingJiHistoricalSourceCount : Nat := 2
def enactingAdjustedTotalCount : Nat := 15
def enactingRawTotalCount : Nat := 17

def jlRetiredActiveTotal : Nat := 97
def jlRetiredInOverrideCount : Nat := 58
def jlRetiredInFrozen576Count : Nat := 39

def limitationReconsiderationCount : Nat := 21
def limitationLitigationCount : Nat := 14

def deptConstitutionCount : Nat := 0
def deptConstitutionalRelatedCount : Nat := 5
def deptCivilCommercialCount : Nat := 105
def deptAdministrativeCount : Nat := 60
def deptEconomicCount : Nat := 97
def deptSocialCount : Nat := 25
def deptEcologyCount : Nat := 82
def deptCriminalCount : Nat := 3
def deptProceduralCount : Nat := 40
def deptCrossUnassignedCount : Nat := 369

inductive NormTier where
  | nationalLaw
  | adminRegulation
  | judicialInterpretation
  deriving DecidableEq, Repr

structure RepealAnchorEntry where
  shortTitle : String
  repealedOn : Nat
  anchorId : String
  deriving DecidableEq, Repr

structure RepealCascadeWitness where
  itemId : String
  tier : NormTier
  targetShortTitle : String
  anchorId : String
  enactingBasisRepealed : Bool
  sourceKnownRepealed : Bool
  deriving DecidableEq, Repr

structure RepealedSourceHistoricalWitness where
  itemId : String
  sourceRecordId : String
  sourceRepealedOn : Nat
  referenceDay : Nat
  enactingBasisRepealed : Bool
  deriving DecidableEq, Repr

structure DanglingParaCascadeWitness where
  itemId : String
  tier : NormTier
  targetShortTitle : String
  citedArticle : Nat
  citedPara : Nat
  actualParas : Nat
  deriving DecidableEq, Repr

structure LimitationClashWitness where
  itemId : String
  anchorId : String
  regDays : Nat
  upperFloorDays : Nat
  conflictWindowDays : Nat
  deriving DecidableEq, Repr

private theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) :
    (xs ++ ys).all p = true := by
  simp [List.all_append, hx, hy]

def repealAnchorRegistry : List RepealAnchorEntry := [
  ⟨"治安管理处罚条例", 20060301, "public_security_law_2006"⟩,
  ⟨"女职工劳动保护规定", 20120428, "female_labor_2012"⟩,
  ⟨"营业税暂行条例", 20171119, "business_tax_repeal_2017"⟩,
  ⟨"行政监察法", 20180320, "supervision_law_2018"⟩,
  ⟨"侵权责任法", 20210101, "civil_code_2021"⟩,
  ⟨"合同法", 20210101, "civil_code_2021"⟩,
  ⟨"婚姻法", 20210101, "civil_code_2021"⟩,
  ⟨"担保法", 20210101, "civil_code_2021"⟩,
  ⟨"收养法", 20210101, "civil_code_2021"⟩,
  ⟨"民法总则", 20210101, "civil_code_2021"⟩,
  ⟨"民法通则", 20210101, "civil_code_2021"⟩,
  ⟨"物权法", 20210101, "civil_code_2021"⟩,
  ⟨"继承法", 20210101, "civil_code_2021"⟩,
  ⟨"噪声污染防治法", 20260815, "eco_code_2026"⟩,
  ⟨"固体废物污染环境防治法", 20260815, "eco_code_2026"⟩,
  ⟨"土壤污染防治法", 20260815, "eco_code_2026"⟩,
  ⟨"大气污染防治法", 20260815, "eco_code_2026"⟩,
  ⟨"放射性污染防治法", 20260815, "eco_code_2026"⟩,
  ⟨"水污染防治法", 20260815, "eco_code_2026"⟩,
  ⟨"海洋环境保护法", 20260815, "eco_code_2026"⟩,
  ⟨"清洁生产促进法", 20260815, "eco_code_2026"⟩,
  ⟨"环境保护法", 20260815, "eco_code_2026"⟩,
  ⟨"环境影响评价法", 20260815, "eco_code_2026"⟩
]

def isRepealedUnderAnchor (shortTitle anchorId : String) (day : Nat) : Bool :=
  repealAnchorRegistry.any (fun r =>
    r.shortTitle == shortTitle && r.anchorId == anchorId && r.repealedOn ≤ day)

def repealWitnessValid (w : RepealCascadeWitness) : Bool :=
  isRepealedUnderAnchor w.targetShortTitle w.anchorId asOfDay && !w.sourceKnownRepealed

def repealedSourceHistoricalValid (w : RepealedSourceHistoricalWitness) : Bool :=
  decide (w.sourceRepealedOn < w.referenceDay)

def danglingWitnessValid (w : DanglingParaCascadeWitness) : Bool :=
  decide (w.actualParas < w.citedPara)

/-- Arithmetic-only witness predicate on given numeric inputs (does NOT adjudicate
regulation clause syntax, special-law exceptions, or calendar-month vs 180-day equivalence). -/
def limitationWitnessValid (w : LimitationClashWitness) : Bool :=
  decide (w.regDays < w.upperFloorDays) &&
  decide (w.conflictWindowDays = w.upperFloorDays - w.regDays)

/-- Seven non-overlapping cross-level categories partition all 786 items. -/
theorem category_partition_sound :
    repealCascadeCount + amendmentDanglingCount + periodLimitationClashCount +
    staleInstitutionCount + crossTierDefinitionCount + repealedSourceHistoricalCount +
    frozenBaselineStatusLagCount = totalCascadeItems := by decide

/-- Three statutory tiers partition all 786 cross-level cascade items. -/
theorem three_tier_item_partition_sound :
    tierNationalCount + tierAdminRegCount + tierJudicialInterpCount = totalCascadeItems := by decide

/-- Source-status adjustment reconciles adjusted counts with raw upstream #1769/#1636/national totals. -/
theorem source_status_reconciliation_sound :
    repealCascadeCount + reclassifiedRepealSourceCount = rawRepealCascadeCount ∧
    amendmentDanglingCount + reclassifiedDanglingSourceCount = rawDanglingRefCount ∧
    reclassifiedRepealSourceCount + reclassifiedDanglingSourceCount = repealedSourceHistoricalCount ∧
    enactingAdjustedTotalCount + enactingJiHistoricalSourceCount = enactingRawTotalCount := by
  decide

/-- Legislative repeal anchors partition all 90 adjusted refToInactive cascade items. -/
theorem repeal_anchor_partition_sound :
    anchorEcoCode2026Count + anchorCivilCode2021Count + anchorSupervision2018Count +
    anchorBusinessTax2017Count + anchorFemaleLabor2012Count + anchorPublicSecurity2006Count =
    repealCascadeCount := by decide

/-- Adjusted enacting-clause repealed parent links sum to 15 (12 admin regs + 3 JIs, embedded without double-counting). -/
theorem enacting_basis_repealed_partition_sound :
    enactingAdminRepealedCount + enactingJiAdjustedCount = enactingAdjustedTotalCount := by decide

/-- Z3 upper-law limitation numeric witnesses partition into 21 reconsideration + 14 litigation entries. -/
theorem limitation_clash_partition_sound :
    limitationReconsiderationCount + limitationLitigationCount = periodLimitationClashCount := by decide

/-- #1729 mirror_active retired_title citations split into #1769 overridden (58) + frozen 576 set (39). -/
theorem judicial_links_retired_reconciliation_sound :
    jlRetiredInOverrideCount + jlRetiredInFrozen576Count = jlRetiredActiveTotal := by decide

/-- Nine NPC legal departments plus explicit unassigned bucket partition all 786 items. -/
theorem department_partition_sound :
    deptConstitutionCount + deptConstitutionalRelatedCount + deptCivilCommercialCount +
    deptAdministrativeCount + deptEconomicCount + deptSocialCount + deptEcologyCount +
    deptCriminalCount + deptProceduralCount + deptCrossUnassignedCount = totalCascadeItems := by decide

private def repealCascadeWitnesses_chunk0 : List RepealCascadeWitness := [
  ⟨"71c63906a47a", .adminRegulation, "行政监察法", "supervision_law_2018", false, false⟩,
  ⟨"db906d7fe921", .adminRegulation, "行政监察法", "supervision_law_2018", false, false⟩,
  ⟨"a03cf05984dd", .adminRegulation, "行政监察法", "supervision_law_2018", false, false⟩,
  ⟨"d990fee2267c", .adminRegulation, "行政监察法", "supervision_law_2018", false, false⟩,
  ⟨"2781e8c13704", .adminRegulation, "行政监察法", "supervision_law_2018", false, false⟩,
  ⟨"f1b805a5afdc", .nationalLaw, "继承法", "civil_code_2021", false, false⟩,
  ⟨"4228e783aa59", .nationalLaw, "继承法", "civil_code_2021", false, false⟩,
  ⟨"f14471771f17", .nationalLaw, "继承法", "civil_code_2021", false, false⟩,
  ⟨"a50634fd62cb", .nationalLaw, "民法通则", "civil_code_2021", false, false⟩,
  ⟨"5c39de430c52", .nationalLaw, "民法通则", "civil_code_2021", false, false⟩,
  ⟨"2df93ed1dd55", .nationalLaw, "继承法", "civil_code_2021", false, false⟩,
  ⟨"63cd53a6c516", .adminRegulation, "担保法", "civil_code_2021", false, false⟩,
  ⟨"0fd534dcc0f6", .adminRegulation, "合同法", "civil_code_2021", false, false⟩,
  ⟨"d42f97741832", .adminRegulation, "继承法", "civil_code_2021", false, false⟩,
  ⟨"616b8f378389", .judicialInterpretation, "物权法", "civil_code_2021", true, false⟩,
  ⟨"89d7de7c2565", .judicialInterpretation, "担保法", "civil_code_2021", false, false⟩,
  ⟨"e41303011020", .judicialInterpretation, "民法通则", "civil_code_2021", false, false⟩,
  ⟨"1f3548f04d1f", .judicialInterpretation, "物权法", "civil_code_2021", true, false⟩,
  ⟨"83315808a227", .judicialInterpretation, "民法通则", "civil_code_2021", true, false⟩,
  ⟨"704922317c75", .judicialInterpretation, "民法通则", "civil_code_2021", false, false⟩,
  ⟨"f63f59960faa", .judicialInterpretation, "民法通则", "civil_code_2021", false, false⟩,
  ⟨"3fe718bd5b63", .judicialInterpretation, "物权法", "civil_code_2021", false, false⟩,
  ⟨"1daa634dfd8f", .nationalLaw, "民法通则", "civil_code_2021", false, false⟩,
  ⟨"e6c38b0254ad", .adminRegulation, "治安管理处罚条例", "public_security_law_2006", false, false⟩,
  ⟨"c3453f6f6f31", .adminRegulation, "治安管理处罚条例", "public_security_law_2006", false, false⟩
]

private theorem repealCascadeWitnesses_chunk0_ok : repealCascadeWitnesses_chunk0.all repealWitnessValid = true := by decide

private def repealCascadeWitnesses_chunk1 : List RepealCascadeWitness := [
  ⟨"09cfeed9ec1a", .adminRegulation, "治安管理处罚条例", "public_security_law_2006", false, false⟩,
  ⟨"232302032c54", .adminRegulation, "治安管理处罚条例", "public_security_law_2006", false, false⟩,
  ⟨"129e5d281f5b", .adminRegulation, "治安管理处罚条例", "public_security_law_2006", false, false⟩,
  ⟨"a930e9cf3030", .adminRegulation, "治安管理处罚条例", "public_security_law_2006", false, false⟩,
  ⟨"041ca6666a0d", .adminRegulation, "治安管理处罚条例", "public_security_law_2006", false, false⟩,
  ⟨"2d82c29e0a04", .judicialInterpretation, "治安管理处罚条例", "public_security_law_2006", false, false⟩,
  ⟨"bc4557237d97", .nationalLaw, "侵权责任法", "civil_code_2021", false, false⟩,
  ⟨"28421f5bb77c", .nationalLaw, "合同法", "civil_code_2021", false, false⟩,
  ⟨"6ac228ebe155", .nationalLaw, "民法总则", "civil_code_2021", false, false⟩,
  ⟨"1cb8a168d8be", .nationalLaw, "合同法", "civil_code_2021", false, false⟩,
  ⟨"1f43d2e01a91", .nationalLaw, "合同法", "civil_code_2021", false, false⟩,
  ⟨"553f45c68148", .nationalLaw, "合同法", "civil_code_2021", false, false⟩,
  ⟨"f9a45837a343", .nationalLaw, "环境保护法", "eco_code_2026", false, false⟩,
  ⟨"a60faa86e4f9", .nationalLaw, "环境保护法", "eco_code_2026", false, false⟩,
  ⟨"add85763ee61", .adminRegulation, "营业税暂行条例", "business_tax_repeal_2017", false, false⟩,
  ⟨"6568222f5387", .nationalLaw, "婚姻法", "civil_code_2021", false, false⟩,
  ⟨"e135a88f42be", .adminRegulation, "女职工劳动保护规定", "female_labor_2012", false, false⟩,
  ⟨"36f134dbec32", .nationalLaw, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"3dedef32c067", .nationalLaw, "环境保护法", "eco_code_2026", false, false⟩,
  ⟨"8ec13480adc1", .nationalLaw, "土壤污染防治法", "eco_code_2026", false, false⟩,
  ⟨"db7db6ba51b7", .nationalLaw, "水污染防治法", "eco_code_2026", false, false⟩,
  ⟨"cf164fb02348", .nationalLaw, "水污染防治法", "eco_code_2026", false, false⟩,
  ⟨"43c52724d028", .nationalLaw, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"d20d6a00a832", .nationalLaw, "环境保护法", "eco_code_2026", false, false⟩,
  ⟨"16f2129dfae9", .adminRegulation, "放射性污染防治法", "eco_code_2026", true, false⟩
]

private theorem repealCascadeWitnesses_chunk1_ok : repealCascadeWitnesses_chunk1.all repealWitnessValid = true := by decide

private def repealCascadeWitnesses_chunk2 : List RepealCascadeWitness := [
  ⟨"245b7307a094", .adminRegulation, "固体废物污染环境防治法", "eco_code_2026", false, false⟩,
  ⟨"56c71658031e", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"5ba33b628dda", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"8c081a4c72b6", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"a7016444cc63", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"0a10ab4f177c", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"615a6046e31e", .adminRegulation, "固体废物污染环境防治法", "eco_code_2026", true, false⟩,
  ⟨"6bb1dae20c46", .adminRegulation, "环境保护法", "eco_code_2026", false, false⟩,
  ⟨"9f114f902568", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"faeda10c6d48", .adminRegulation, "海洋环境保护法", "eco_code_2026", true, false⟩,
  ⟨"8a854c0e22a9", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"f35e474526d9", .adminRegulation, "放射性污染防治法", "eco_code_2026", false, false⟩,
  ⟨"caa93aa60527", .adminRegulation, "水污染防治法", "eco_code_2026", false, false⟩,
  ⟨"03bcb82ee0fe", .adminRegulation, "固体废物污染环境防治法", "eco_code_2026", true, false⟩,
  ⟨"419ec875490b", .adminRegulation, "环境影响评价法", "eco_code_2026", true, false⟩,
  ⟨"4d6a38c3576e", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"bc5572b4b3ff", .adminRegulation, "环境保护法", "eco_code_2026", false, false⟩,
  ⟨"c40071d176a0", .adminRegulation, "环境影响评价法", "eco_code_2026", false, false⟩,
  ⟨"66ac76fac8dc", .adminRegulation, "清洁生产促进法", "eco_code_2026", true, false⟩,
  ⟨"2017eeb8387f", .adminRegulation, "放射性污染防治法", "eco_code_2026", false, false⟩,
  ⟨"28299cc582d3", .adminRegulation, "环境保护法", "eco_code_2026", false, false⟩,
  ⟨"2cfc4c01b369", .adminRegulation, "放射性污染防治法", "eco_code_2026", true, false⟩,
  ⟨"70ee0b015b36", .adminRegulation, "放射性污染防治法", "eco_code_2026", false, false⟩,
  ⟨"fe51ebd91daf", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"4e362a47b519", .adminRegulation, "海洋环境保护法", "eco_code_2026", true, false⟩
]

private theorem repealCascadeWitnesses_chunk2_ok : repealCascadeWitnesses_chunk2.all repealWitnessValid = true := by decide

private def repealCascadeWitnesses_chunk3 : List RepealCascadeWitness := [
  ⟨"0f2468051b73", .adminRegulation, "放射性污染防治法", "eco_code_2026", false, false⟩,
  ⟨"a94605bab7cc", .adminRegulation, "放射性污染防治法", "eco_code_2026", false, false⟩,
  ⟨"de4d2a0d4149", .adminRegulation, "固体废物污染环境防治法", "eco_code_2026", true, false⟩,
  ⟨"f79528c2a633", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"8df2e818acec", .adminRegulation, "固体废物污染环境防治法", "eco_code_2026", false, false⟩,
  ⟨"3cf5f04d5ac4", .adminRegulation, "固体废物污染环境防治法", "eco_code_2026", false, false⟩,
  ⟨"53625a77a826", .adminRegulation, "环境保护法", "eco_code_2026", true, false⟩,
  ⟨"97e717bc8e52", .adminRegulation, "环境影响评价法", "eco_code_2026", false, false⟩,
  ⟨"23d8371fb5f7", .adminRegulation, "海洋环境保护法", "eco_code_2026", false, false⟩,
  ⟨"adb9473f3247", .adminRegulation, "海洋环境保护法", "eco_code_2026", true, false⟩,
  ⟨"095fa25fd227", .adminRegulation, "海洋环境保护法", "eco_code_2026", true, false⟩,
  ⟨"38ba390216a0", .adminRegulation, "放射性污染防治法", "eco_code_2026", false, false⟩,
  ⟨"f0eb9b5877c6", .adminRegulation, "环境保护法", "eco_code_2026", false, false⟩,
  ⟨"932f0659696a", .adminRegulation, "水污染防治法", "eco_code_2026", false, false⟩,
  ⟨"1d7934b28993", .judicialInterpretation, "环境保护法", "eco_code_2026", false, false⟩
]

private theorem repealCascadeWitnesses_chunk3_ok : repealCascadeWitnesses_chunk3.all repealWitnessValid = true := by decide

def repealCascadeWitnesses : List RepealCascadeWitness :=
  repealCascadeWitnesses_chunk0 ++ repealCascadeWitnesses_chunk1 ++ repealCascadeWitnesses_chunk2 ++ repealCascadeWitnesses_chunk3

/-- Every one of the 90 source-adjusted three-tier refToInactive witnesses cites an instrument repealed on or before asOfDay under its recorded anchor and is not from a known-repealed source JI. -/
theorem all_repeal_cascade_witnesses_valid : repealCascadeWitnesses.all repealWitnessValid = true := by
  unfold repealCascadeWitnesses
  exact list_all_append (list_all_append (list_all_append (repealCascadeWitnesses_chunk0_ok) repealCascadeWitnesses_chunk1_ok) repealCascadeWitnesses_chunk2_ok) repealCascadeWitnesses_chunk3_ok

/-- Exact witness count and enacting-basis subset count for repealCascadeWitnesses (non-vacuous). -/
theorem repeal_cascade_witness_counts :
    repealCascadeWitnesses.length = repealCascadeCount ∧
    (repealCascadeWitnesses.filter (fun w => w.enactingBasisRepealed)).length = enactingAdjustedTotalCount := by
  decide

private def repealedSourceHistoricalWitnesses_chunk0 : List RepealedSourceHistoricalWitness := [
  ⟨"a2d0d383bd90", "23381085d8bf", 20260501, 20261212, false⟩,
  ⟨"7ac7d4395cdd", "f7b5b9df53ed", 20260201, 20260815, true⟩,
  ⟨"9f359adf64ad", "3322cdf6b3ef", 20230901, 20260815, false⟩,
  ⟨"7d3ed457ec9a", "3322cdf6b3ef", 20230901, 20260815, false⟩,
  ⟨"05f52fa31eb5", "3322cdf6b3ef", 20230901, 20260815, false⟩,
  ⟨"f55d486d9c7e", "3322cdf6b3ef", 20230901, 20260815, false⟩,
  ⟨"4310456138d2", "3322cdf6b3ef", 20230901, 20260815, true⟩,
  ⟨"05918e7b329c", "3322cdf6b3ef", 20230901, 20260815, false⟩
]

private theorem repealedSourceHistoricalWitnesses_chunk0_ok : repealedSourceHistoricalWitnesses_chunk0.all repealedSourceHistoricalValid = true := by decide

def repealedSourceHistoricalWitnesses : List RepealedSourceHistoricalWitness :=
  repealedSourceHistoricalWitnesses_chunk0

/-- Every one of the 8 reclassified historical-source JI citations comes from a JI officially repealed strictly prior to the target repeal anchor or asOfDay. -/
theorem all_repealed_source_historical_witnesses_valid : repealedSourceHistoricalWitnesses.all repealedSourceHistoricalValid = true := by
  unfold repealedSourceHistoricalWitnesses
  exact repealedSourceHistoricalWitnesses_chunk0_ok

/-- Exact count and enacting-basis count for reclassified historical-source JI witnesses. -/
theorem repealed_source_historical_witness_counts :
    repealedSourceHistoricalWitnesses.length = repealedSourceHistoricalCount ∧
    (repealedSourceHistoricalWitnesses.filter (fun w => w.enactingBasisRepealed)).length = enactingJiHistoricalSourceCount := by
  decide

private def danglingRefWitnesses_chunk0 : List DanglingParaCascadeWitness := [
  ⟨"2c2c418ab793", .adminRegulation, "著作权法", 16, 2, 1⟩,
  ⟨"5dd54708df21", .judicialInterpretation, "专利法", 59, 2, 1⟩,
  ⟨"967bbfae812d", .judicialInterpretation, "公司法", 37, 2, 1⟩,
  ⟨"1c30342e1401", .judicialInterpretation, "公司法", 151, 3, 2⟩,
  ⟨"fe9e6991bf13", .judicialInterpretation, "公司法", 151, 3, 2⟩,
  ⟨"b71ec8ff4b80", .judicialInterpretation, "公司法", 71, 3, 2⟩,
  ⟨"9c45ab183093", .judicialInterpretation, "公司法", 151, 3, 2⟩,
  ⟨"82c46b9a0557", .judicialInterpretation, "公司法", 71, 3, 2⟩,
  ⟨"ef61c5e979fc", .judicialInterpretation, "海商法", 169, 3, 1⟩,
  ⟨"e0a7f0ce4dfe", .judicialInterpretation, "海商法", 169, 2, 1⟩,
  ⟨"1ad4622b85f5", .judicialInterpretation, "行政处罚法", 29, 2, 1⟩,
  ⟨"c7b60eed8ca2", .judicialInterpretation, "反不正当竞争法", 12, 2, 1⟩,
  ⟨"da9bb96afc67", .judicialInterpretation, "反不正当竞争法", 9, 4, 2⟩,
  ⟨"402f61cdd9f5", .judicialInterpretation, "反不正当竞争法", 9, 4, 2⟩,
  ⟨"0be24e16ffaf", .judicialInterpretation, "反不正当竞争法", 12, 2, 1⟩,
  ⟨"735e8f59c266", .judicialInterpretation, "反不正当竞争法", 9, 4, 2⟩,
  ⟨"c87c6ff3678a", .judicialInterpretation, "反不正当竞争法", 32, 2, 1⟩,
  ⟨"1f7f60eea213", .judicialInterpretation, "反不正当竞争法", 17, 4, 1⟩,
  ⟨"dbcfbbd3ad1a", .judicialInterpretation, "反不正当竞争法", 9, 4, 2⟩,
  ⟨"9d6c486e9bc5", .judicialInterpretation, "反不正当竞争法", 9, 4, 2⟩,
  ⟨"8ffd60b65bd8", .judicialInterpretation, "反不正当竞争法", 12, 2, 1⟩,
  ⟨"b592641d246f", .judicialInterpretation, "反不正当竞争法", 9, 3, 2⟩,
  ⟨"550e2f46ab33", .judicialInterpretation, "反不正当竞争法", 17, 4, 1⟩,
  ⟨"e37beade5633", .judicialInterpretation, "刑法", 360, 2, 1⟩,
  ⟨"45c32fdb858f", .judicialInterpretation, "仲裁法", 20, 2, 1⟩,
  ⟨"83cfad59fd63", .judicialInterpretation, "仲裁法", 20, 2, 1⟩
]

private theorem danglingRefWitnesses_chunk0_ok : danglingRefWitnesses_chunk0.all danglingWitnessValid = true := by decide

private def danglingRefWitnesses_chunk1 : List DanglingParaCascadeWitness := [
  ⟨"45532ff2795c", .judicialInterpretation, "刑事诉讼法", 171, 2, 1⟩,
  ⟨"948451fb3f04", .judicialInterpretation, "刑事诉讼法", 225, 2, 1⟩,
  ⟨"6a007d685314", .judicialInterpretation, "刑事诉讼法", 171, 2, 1⟩,
  ⟨"6b43f4d87a99", .judicialInterpretation, "刑事诉讼法", 128, 2, 1⟩,
  ⟨"38e212206e0a", .judicialInterpretation, "民事诉讼法", 252, 2, 1⟩,
  ⟨"0d4078c9b8b4", .judicialInterpretation, "民事诉讼法", 208, 3, 1⟩,
  ⟨"9554371da273", .judicialInterpretation, "民事诉讼法", 65, 2, 1⟩,
  ⟨"b189137bd76d", .judicialInterpretation, "民事诉讼法", 65, 2, 1⟩,
  ⟨"f70f880f613b", .judicialInterpretation, "民事诉讼法", 244, 2, 1⟩,
  ⟨"d7e07071b898", .judicialInterpretation, "民事诉讼法", 238, 2, 1⟩,
  ⟨"873479d53f0f", .judicialInterpretation, "民事诉讼法", 237, 2, 1⟩,
  ⟨"2e56903b8583", .judicialInterpretation, "民事诉讼法", 237, 2, 1⟩,
  ⟨"93a63c1a5666", .judicialInterpretation, "民事诉讼法", 237, 2, 1⟩,
  ⟨"03f913b6771c", .judicialInterpretation, "民事诉讼法", 237, 2, 1⟩,
  ⟨"3a0e284316f5", .judicialInterpretation, "民事诉讼法", 44, 2, 1⟩,
  ⟨"92f69c388b1d", .judicialInterpretation, "民事诉讼法", 245, 2, 1⟩,
  ⟨"40e4eb92836c", .judicialInterpretation, "民事诉讼法", 237, 2, 1⟩,
  ⟨"92d4d18c6bbd", .judicialInterpretation, "民事诉讼法", 237, 2, 1⟩,
  ⟨"b2ab8ffb3c65", .judicialInterpretation, "民事诉讼法", 237, 2, 1⟩,
  ⟨"affa90d35e67", .judicialInterpretation, "民事诉讼法", 208, 3, 1⟩,
  ⟨"ed320c418dc7", .judicialInterpretation, "民事诉讼法", 101, 3, 2⟩,
  ⟨"44b9eed9b7ce", .judicialInterpretation, "民事诉讼法", 237, 2, 1⟩,
  ⟨"df37a56faefc", .judicialInterpretation, "民事诉讼法", 244, 2, 1⟩,
  ⟨"3376e3427f6d", .judicialInterpretation, "行政诉讼法", 71, 2, 1⟩
]

private theorem danglingRefWitnesses_chunk1_ok : danglingRefWitnesses_chunk1.all danglingWitnessValid = true := by decide

def danglingRefWitnesses : List DanglingParaCascadeWitness :=
  danglingRefWitnesses_chunk0 ++ danglingRefWitnesses_chunk1

/-- Every one of the 50 source-adjusted cross-tier dangling paragraph witnesses cites a paragraph strictly exceeding the current upper law article's paragraph count. -/
theorem all_dangling_ref_witnesses_valid : danglingRefWitnesses.all danglingWitnessValid = true := by
  unfold danglingRefWitnesses
  exact list_all_append (danglingRefWitnesses_chunk0_ok) danglingRefWitnesses_chunk1_ok

/-- Exact witness count for danglingRefWitnesses (non-vacuous). -/
theorem dangling_ref_witness_count :
    danglingRefWitnesses.length = amendmentDanglingCount := by decide

private def limitationClashWitnesses_chunk0 : List LimitationClashWitness := [
  ⟨"e82122733480", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"d730c45a4663", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"16a0515f35cf", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"ed1777caf8ca", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"f694452f7f61", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"ce0a6dfa4cd3", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"b17b8c813de5", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"0de253234e15", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"0e2351f0ed7b", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"b56b206a6772", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"0f24bb338d3d", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"0b6b562ef67e", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"175544dde3c5", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"822b90327622", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"762512b5f622", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"609ccf3ab05e", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"112bd9d2cb68", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"b61d939a2c3b", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"deb9ffdbc7ae", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"b481df1afb0c", "admin_reconsideration_law_2023", 15, 60, 45⟩
]

private theorem limitationClashWitnesses_chunk0_ok : limitationClashWitnesses_chunk0.all limitationWitnessValid = true := by decide

private def limitationClashWitnesses_chunk1 : List LimitationClashWitness := [
  ⟨"201f5fe14dfc", "admin_reconsideration_law_2023", 15, 60, 45⟩,
  ⟨"ef7c3b547cd3", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"faa5ce347df5", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"9a9f3f51e478", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"97fdf628219e", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"60471e0684e6", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"0f2f0362a7a3", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"b0b952afee4e", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"830bb0754c0f", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"065eeb510c75", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"d067729a8e28", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"85f114e9469d", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"3a8f5bb46071", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"e29b13e74c2e", "admin_litigation_law_2015", 15, 180, 165⟩,
  ⟨"ac72a11da96e", "admin_litigation_law_2015", 15, 180, 165⟩
]

private theorem limitationClashWitnesses_chunk1_ok : limitationClashWitnesses_chunk1.all limitationWitnessValid = true := by decide

def limitationClashWitnesses : List LimitationClashWitness :=
  limitationClashWitnesses_chunk0 ++ limitationClashWitnesses_chunk1

/-- Arithmetic-only bound proof: for all 35 Z3 limitation inputs, regDays < upperFloorDays and conflictWindowDays = upperFloorDays - regDays (clause syntax and statutory 6-month legal applicability remain pending legal review). -/
theorem all_limitation_clash_witnesses_valid : limitationClashWitnesses.all limitationWitnessValid = true := by
  unfold limitationClashWitnesses
  exact list_all_append (limitationClashWitnesses_chunk0_ok) limitationClashWitnesses_chunk1_ok

/-- Exact witness count for limitationClashWitnesses (non-vacuous). -/
theorem limitation_clash_witness_count :
    limitationClashWitnesses.length = periodLimitationClashCount := by decide

/-! ## Pure Kernel Theorems: `CnLaw.Kernel.Organization` Institutional Reform & Residual Authority -/

/-- Universal kernel theorem: for ANY archive, grant, request, and delegation list,
if `resolveOrgAt orgs grant.grantee req.day = .ended reason endedRec` (e.g. an agency
abolished or merged in institutional reform), `evaluateAuthority` can NEVER return `.authorized`. -/
theorem ended_grantee_never_authorized
    (orgs : List OrgRecord) (grant g : AuthorityGrant) (req : AuthorityRequest)
    (delegations : List DelegationLink) (reason : OrgEventKind) (endedRec activeRec : OrgRecord)
    (hended : resolveOrgAt orgs grant.grantee req.day = .ended reason endedRec) :
    evaluateAuthority orgs grant req delegations ≠ .authorized g activeRec := by
  intro hauth
  have hact := (evaluateAuthority_authorized_sound hauth).2.2.2.2.1
  rw [hended] at hact
  cases hact

-- Controlled institutional-reform archive anchored to 2018 & 2023 State Council reforms
-- (reusing `stateCouncilOrgId`, `nfraOrgId`, and statutory `OrgType` tags from OrganizationAuthority).
-- Modeling boundary (per 国发〔2018〕17号): hanging/rollout dates (`2018-04-10`, `2018-04-16`, `2023-05-18`)
-- act as controlled archive cutover points and do NOT claim instantaneous termination of transitional duties
-- where State Council reform decisions expressly preserve interim performance prior to duty handover.
def prcTerritoryId : TerritoryId := ⟨"cn-national"⟩
def saicOrgId : OrgId := ⟨"cn-saic-legacy"⟩
def samrOrgId : OrgId := ⟨"cn-samr"⟩
def mepOrgId : OrgId := ⟨"cn-mep-legacy"⟩
def meeOrgId : OrgId := ⟨"cn-mee"⟩
def sawsOrgId : OrgId := ⟨"cn-saws-legacy"⟩
def memOrgId : OrgId := ⟨"cn-mem"⟩
def cbircOrgId : OrgId := ⟨"cn-cbirc-legacy"⟩

def reformOrgArchive : List OrgRecord := [
  { org := saicOrgId, name := "国家工商行政管理总局", orgType := orgTypeDirectAdminAgency
    superior := some stateCouncilOrgId, territory := prcTerritoryId
    functions := ["market_registration", "commercial_supervision"]
    begins := 20010410, ending := some (20180410, .merged), successor := some samrOrgId
    basisRef := "受控档案切换点模型：2001年4月升格正部级（受控前置起点2001-04-10）；2018-03-17全国人大批准方案，取2018-04-10挂牌节点作档案切换点（不否定国发〔2018〕17号职责过渡衔接规则）" },
  { org := samrOrgId, name := "国家市场监督管理总局", orgType := orgTypeDirectAdminAgency
    superior := some stateCouncilOrgId, territory := prcTerritoryId
    functions := ["market_registration", "commercial_supervision", "quality_supervision"]
    begins := 20180410, ending := none, successor := none
    basisRef := "受控档案切换点模型：2018-03-17十三届全国人大一次会议批准《国务院机构改革方案》，取2018-04-10挂牌节点作档案起点（职责移交过渡依国发〔2018〕17号另行核定）" },
  { org := mepOrgId, name := "环境保护部", orgType := orgTypeConstituentDept
    superior := some stateCouncilOrgId, territory := prcTerritoryId
    functions := ["environmental_protection"]
    begins := 20080315, ending := some (20180416, .merged), successor := some meeOrgId
    basisRef := "受控档案切换点模型：2008-03-15十一届全国人大一次会议批准组建；2018-03-17批准方案，取2018-04-16生态环境部挂牌日作档案切换点（过渡履职依国发〔2018〕17号另行核定）" },
  { org := meeOrgId, name := "生态环境部", orgType := orgTypeConstituentDept
    superior := some stateCouncilOrgId, territory := prcTerritoryId
    functions := ["environmental_protection", "climate_change"]
    begins := 20180416, ending := none, successor := none
    basisRef := "受控档案切换点模型：2018-03-17十三届全国人大一次会议批准方案，2018-04-16正式挂牌成立（过渡履职依国发〔2018〕17号另行核定）" },
  { org := sawsOrgId, name := "国家安全生产监督管理总局", orgType := orgTypeDirectAdminAgency
    superior := some stateCouncilOrgId, territory := prcTerritoryId
    functions := ["work_safety_supervision"]
    begins := 20050223, ending := some (20180416, .merged), successor := some memOrgId
    basisRef := "受控档案切换点模型：2005年2月升格国务院直属机构（受控前置起点2005-02-23）；2018-03-17批准方案，取2018-04-16应急管理部挂牌日作档案切换点（过渡履职依国发〔2018〕17号另行核定）" },
  { org := memOrgId, name := "应急管理部", orgType := orgTypeConstituentDept
    superior := some stateCouncilOrgId, territory := prcTerritoryId
    functions := ["work_safety_supervision", "emergency_management"]
    begins := 20180416, ending := none, successor := none
    basisRef := "受控档案切换点模型：2018-03-17十三届全国人大一次会议批准方案，2018-04-16正式挂牌成立（过渡履职依国发〔2018〕17号另行核定）" },
  { org := cbircOrgId, name := "中国银行保险监督管理委员会", orgType := orgTypeDirectPublicInstitution
    superior := some stateCouncilOrgId, territory := prcTerritoryId
    functions := ["banking_insurance_supervision"]
    begins := 20180408, ending := some (20230518, .dissolved), successor := some nfraOrgId
    basisRef := "受控档案切换点模型：2018-04-08挂牌；2023-03-10十四届全国人大一次会议批准方案，取2023-05-18国家金融监管总局挂牌日作档案切换点" },
  { org := nfraOrgId, name := "国家金融监督管理总局", orgType := orgTypeDirectAdminAgency
    superior := some stateCouncilOrgId, territory := prcTerritoryId
    functions := ["banking_insurance_supervision", "financial_consumer_protection"]
    begins := 20230518, ending := none, successor := none
    basisRef := "受控档案切换点模型：2023-03-10改革方案批准组建，2023-05-18正式挂牌成立（国务院直属机构）" }
]

-- Controlled residual grants modeling unamended statute text still naming pre-reform agencies.
def legacySaicResidualGrant : AuthorityGrant :=
  { grantId := "fixture-legacy-saic-supervision"
    source := .statutorySubstantive
    grantor := none
    grantee := saicOrgId
    allowedGranteeTypes := [orgTypeDirectAdminAgency]
    matters := ["commercial_supervision"]
    territory := .dynamicDivision prcTerritoryId
    begins := 20010410
    ending := none
    basis := { sourceKind := "controlled_fixture", title := "受控复算夹具：未随2018机构改革清理旧称的工商监督授权", citation := "对应跨层级544处机构旧称残留" } }

def legacyCbircResidualGrant : AuthorityGrant :=
  { grantId := "fixture-legacy-cbirc-supervision"
    source := .statutorySubstantive
    grantor := none
    grantee := cbircOrgId
    allowedGranteeTypes := [orgTypeDirectPublicInstitution]
    matters := ["banking_insurance_supervision"]
    territory := .dynamicDivision prcTerritoryId
    begins := 20180408
    ending := none
    basis := { sourceKind := "controlled_fixture", title := "受控复算夹具：未随2023机构改革清理旧称的银保监监督授权", citation := "对应2023机构改革后银保监会旧称残留" } }

def successorNfraGrant : AuthorityGrant :=
  { grantId := "fixture-successor-nfra-supervision"
    source := .statutorySubstantive
    grantor := none
    grantee := nfraOrgId
    allowedGranteeTypes := [orgTypeDirectAdminAgency]
    matters := ["banking_insurance_supervision"]
    territory := .dynamicDivision prcTerritoryId
    begins := 20230518
    ending := none
    basis := { sourceKind := "controlled_fixture", title := "受控复算夹具：国家金融监督管理总局承继后的金融监管授权", citation := "2023-05-18正式挂牌承继" } }

/-- On asOfDay (2026-12-12), all four abolished/merged pre-reform agencies resolve to `.ended`
while all four post-reform successor agencies resolve to `.active`. -/
theorem stale_reform_orgs_ended_at_as_of :
    (match resolveOrgAt reformOrgArchive saicOrgId asOfDay with | .ended .merged _ => true | _ => false) = true ∧
    (match resolveOrgAt reformOrgArchive mepOrgId asOfDay with | .ended .merged _ => true | _ => false) = true ∧
    (match resolveOrgAt reformOrgArchive sawsOrgId asOfDay with | .ended .merged _ => true | _ => false) = true ∧
    (match resolveOrgAt reformOrgArchive cbircOrgId asOfDay with | .ended .dissolved _ => true | _ => false) = true ∧
    (match resolveOrgAt reformOrgArchive samrOrgId asOfDay with | .active _ => true | _ => false) = true ∧
    (match resolveOrgAt reformOrgArchive meeOrgId asOfDay with | .active _ => true | _ => false) = true ∧
    (match resolveOrgAt reformOrgArchive memOrgId asOfDay with | .active _ => true | _ => false) = true ∧
    (match resolveOrgAt reformOrgArchive nfraOrgId asOfDay with | .active _ => true | _ => false) = true := by
  decide

/-- Invoking an unamended pre-2018 SAIC grant on the controlled archive cutover day 2018-04-10 and asOfDay
is strictly denied as `.granteeNotActive`, whereas on 2018-04-09 under established facts it was `.authorized`. -/
theorem stale_saic_grant_denied_post_2018_reform :
    evaluateAuthority reformOrgArchive legacySaicResidualGrant
      ⟨saicOrgId, "commercial_supervision", 20180410, .established, .established, .negated, false⟩ =
      .denied .granteeNotActive ∧
    evaluateAuthority reformOrgArchive legacySaicResidualGrant
      ⟨saicOrgId, "commercial_supervision", asOfDay, .established, .established, .negated, false⟩ =
      .denied .granteeNotActive ∧
    (match evaluateAuthority reformOrgArchive legacySaicResidualGrant
      ⟨saicOrgId, "commercial_supervision", 20180409, .established, .established, .negated, false⟩ with
     | .authorized _ _ => true | _ => false) = true := by
  decide

/-- Invoking an unamended pre-2023 CBIRC grant on 2023-05-18 and asOfDay is denied as `.granteeNotActive`,
while 2023-05-17 (day before NFRA launch) was `.authorized`; post-reform NFRA grant authorizes when
factual conditions are `.established` and remains `.undetermined` when factual conditions are `.undetermined`. -/
theorem stale_cbirc_grant_denied_and_nfra_tristate_post_2023 :
    evaluateAuthority reformOrgArchive legacyCbircResidualGrant
      ⟨cbircOrgId, "banking_insurance_supervision", 20230518, .established, .established, .negated, false⟩ =
      .denied .granteeNotActive ∧
    evaluateAuthority reformOrgArchive legacyCbircResidualGrant
      ⟨cbircOrgId, "banking_insurance_supervision", asOfDay, .established, .established, .negated, false⟩ =
      .denied .granteeNotActive ∧
    (match evaluateAuthority reformOrgArchive legacyCbircResidualGrant
      ⟨cbircOrgId, "banking_insurance_supervision", 20230517, .established, .established, .negated, false⟩ with
     | .authorized _ _ => true | _ => false) = true ∧
    (match evaluateAuthority reformOrgArchive successorNfraGrant
      ⟨nfraOrgId, "banking_insurance_supervision", asOfDay, .established, .established, .negated, false⟩ with
     | .authorized _ _ => true | _ => false) = true ∧
    evaluateAuthority reformOrgArchive successorNfraGrant
      ⟨nfraOrgId, "banking_insurance_supervision", asOfDay, .established, .undetermined, .negated, false⟩ =
      .undetermined .exerciseConditionUndetermined := by
  decide

/-! ## Pure Kernel Theorems: `CnLaw.Kernel.InterpretiveAuthority` Repeal-Window Cascade -/

/-- Universal kernel theorem: for ANY competence policy, authorization record, and calendar day,
if `a.basis.activeOn day = false` (e.g. after an official repeal date), `authorize` can NEVER
yield `.authorized` or `.authorizedPendingFiling`, and `bindingForConclusion` is strictly `false`. -/
theorem inactive_ji_never_binding (policy : CompetencePolicy)
    (a : InterpretiveAuthorization) (day : Nat)
    (hinact : a.basis.activeOn day = false) :
    bindingForConclusion policy a day = false ∧
    effectOf a (authorize policy a day) = .none := by
  unfold bindingForConclusion effectOf authorize
  by_cases hev : evidenceComplete a = true
  · simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hc : carrierConsistent a <;> simp only []
    · cases hcomp : competentOn policy a <;> simp only []
      · by_cases hproc : procedureOk a = true
        · simp only [hproc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hdoc : documentNumberConsistent a <;> simp only []
          · by_cases hlt : day < a.publication.effectiveOn
            · simp [hlt]
            · simp [hlt, hinact]
          · simp
          · simp
        · simp [hproc]
      · simp
      · simp
    · simp
    · simp
  · simp [hev]

-- Concrete boundary fixture for `eda1324300e6` (《两高关于办理侵犯知识产权刑事案件具体应用法律若干问题的解释（三）》,
-- 法释〔2020〕10号, effective 2020-09-14 per mirror, officially repealed 2025-04-26 by 法释〔2025〕5号 Art. 31).
-- Controlled fixture inputs for publishedOn/filingDeadlineOn/evidenceKnownOn isolate the repeal boundary.
def ipCriminalJi3Fixture (verifiedText : Bool) : InterpretiveAuthorization :=
  { basis := {
      kind := .judicialInterpretation
      sourceTitle := "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件具体应用法律若干问题的解释（三）"
      documentNumber := "法释〔2020〕10号"
      effectiveDate := some 20200914
      endDate := some 20250426
    }
    issuer := .organization supremeCourtIdentity.expected
    matter := .trialApplication
    procedure := {
      passedJudicialCommittee := true
      publishedAsOfficialGazette := verifiedText
      documentNumber := "法释〔2020〕10号"
      documentNumberIssuer := some supremeCourtIdentity.expected
      numberMatchesForm := true
      formIsRecognized := true
    }
    publication := {
      publishedOn := 20200914
      effectiveOn := 20200914
      filingDeadlineOn := 20201014
      evidenceKnownOn := some 20201001
    }
    issuerVerified := .established
    textVerified := if verifiedText then .established else .undetermined
    factsVerified := if verifiedText then .established else .undetermined }

/-- On 2025-04-26 (法释〔2025〕5号 effective/repeal day) and asOfDay (2026-12-12), even under a
controlled full-evidence fixture, `eda1324300e6` is strictly rejected as `.unauthorized .expiredOrRepealed`
with zero binding effect. -/
theorem ip_criminal_ji3_repealed_at_20250426 :
    authorize competence (ipCriminalJi3Fixture true) 20250426 = .unauthorized .expiredOrRepealed ∧
    authorize competence (ipCriminalJi3Fixture true) asOfDay = .unauthorized .expiredOrRepealed ∧
    effectOf (ipCriminalJi3Fixture true) (authorize competence (ipCriminalJi3Fixture true) asOfDay) = .none ∧
    bindingForConclusion competence (ipCriminalJi3Fixture true) asOfDay = false := by
  decide

/-- Non-vacuity boundary: on 2025-04-25 (the day immediately preceding repeal by 法释〔2025〕5号),
the same controlled full-evidence fixture was `.authorized` and binding. -/
theorem ip_criminal_ji3_active_day_before_repeal :
    authorize competence (ipCriminalJi3Fixture true) 20250425 = .authorized ∧
    bindingForConclusion competence (ipCriminalJi3Fixture true) 20250425 = true := by
  decide

/-- Epistemic boundary: when mirror text/facts remain unverified (`verifiedText = false`),
`authorize` returns `.pendingVerification` and `bindingForConclusion = false`, illustrating why
unverified mirror entries require independent official-repeal reconciliation outside raw mirror status. -/
theorem ip_criminal_ji3_mirror_unverified_stays_pending :
    authorize competence (ipCriminalJi3Fixture false) asOfDay = .pendingVerification ∧
    bindingForConclusion competence (ipCriminalJi3Fixture false) asOfDay = false := by
  decide

end CnLaw.Generated.CrossLevelCascadeAudit

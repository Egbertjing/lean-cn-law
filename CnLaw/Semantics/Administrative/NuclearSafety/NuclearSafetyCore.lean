import Init

import CnLaw.Kernel.LegalModel.Attributes
/-!
# CnLaw.Semantics.NuclearSafetyCore — 《中华人民共和国核安全法》核心条文语义建模

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`，94 条 / 181 款）；
本法不在 `corpus/*.md` main 90 之内——先例为 CnLaw/Findings/NationalSweepDiscoveries.lean
对非主语料法律的处理方式；文本来源为全国人大法律法规数据库与仓库骨架锚
lexifina/china-law@8cfb75cfc5（CnLawNational/N/Administrative/S066/Part001.lean、Part002.lean 与
CnLawNational/S/Administrative/S066.lean）。本模块逐字引文除下文明确标注「经官本补入」的
**五项列举项**（第 75 条第（三）项、第 77 条第（五）项、第 79 条第（一）项、第 83 条第（一）项、
第 86 条第（一）项）外，均抄自上述骨架文本，不另行编造；该五项及第 75 条六项、第 77 条五项
的完整枚举内容均经全国人大法律法规数据库（flk.npc.gov.cn 条目
`2c909fdd678bf17901678bf8592a0a19`，2026-12-12 检索）逐字复核（骨架 Norm 只收条首、未展开
列举项，故这五项属官本补入而非骨架引文）。

全法盘点声明：94 条中 L1 骨架与 L2 Norm 已全量，深度精证仅本模块 3 组核心候选；其余数值/
罚则条款见 `results/national_300_norms/numeric_penalty_catalog.jsonl`（`law_id = cn_04_066`
共 23 行）与 `results/national_300_norms/norm_tension_candidates.jsonl`（6 组），待后续按章
推进，原则 / 裁量条款标注不深核。

编号核验列表（按组）：
- A 组（第 27、28 条）：第 27 条第 3 款运行许可证有效期与第 28 条届满前五年延期申请——
  s_27 第 3 款（i_53）、s_28（i_55）逐字核对。
- B 组（第 93、79、85 条）：第 93 条第 4 款核设施营运单位定义（i_173）、第 79 条罚则主语
  （i_154 条首）、第 85 条未经许可持有核材料（i_160）逐字核对。骨架中第 79 条列举项文
  未展开（s_79 仅记子项号），其第（一）项「未经许可，从事核设施建造、运行或者退役等活动
  的」已经全国人大法律法规数据库官本逐字核对补入（见 OperatorFacts 处），与模型参数
  `unlicensedConstructionOrOperation` 对应。
- C 组（第 66、75、77 条）：第 66 条征求意见并反馈（i_133、i_134）、第 75 条处分首句
  （i_150）、第 77 条责令改正首句（i_152）逐字核对；第 75 条第（三）项「核设施所在地
  省、自治区、直辖市人民政府未就影响公众利益的重大核安全事项征求利益相关方意见的」与
  第 77 条第（五）项「核设施营运单位未就涉及公众利益的重大核安全事项征求利益相关方意见
  的」同样经官本逐字核对补入——两项均只及“未征求”，未及“未反馈”。

建模边界：月份以整数计，签发月为 0，设计寿期 `L` 个月即运行许可证有效期（月）；
续期申请截止为届满前 60 个月（条文「五年」按 12 月/年折算，属建模约定）。定性待法学复核：
A = legislativeDefect 候选（条件式）、B = legislativeDefect 候选、C = interpretiveGap 候选；
不新增 SEMANTIC_FAULTS；`inScope` 与各事实参数均由外部认定。

前提核查（A 组）：本组悬崖仅在存在设计寿期短于 60 个月的持证核设施时成立。我国核动力厂设计
寿期实务为 30–60 年（「华龙一号」设计寿命 60 年），研究堆及放射性废物处理、贮存设施亦以十年
计；`L < 60` 月属高度边缘、可能不可实现的情景，反例设施类型为假设而非已获规范确认的类型。
故 A 组应读作「条件式开放问题」：若配套规范设有设计寿期下限使 `L ≥ 60` 恒成立，则悬崖不可
实现，本组不构成立法瑕疵。该前提未经外部规范核实，不作确认缺陷主张。

前提核查（B 组）：本组结论限于**本法罚则内部**。经官本逐条核对，本法对「未经许可」另有主体
中立的罚则：第 83 条第（一）项「未经许可，为核设施提供核安全设备设计、制造、安装或者无损
检验服务的」、第 86 条第（一）项「未经许可，从事放射性废物处理、贮存、处置活动的」，二者
条首都以「有下列情形之一的」直接开列、不附加「核设施营运单位」主语；唯独第 79 条第（一）项
「未经许可，从事核设施建造、运行或者退役等活动的」被限定在第 79 条条首的「核设施营运单位」
之内，而第 93 条第 4 款的定义以「申请或者持有」许可证为前提。该对照组说明立法者对同类「未经
许可」行为通常不加主体限定，第 79 条加主语后与定义不衔接才是异常。

**法外兜底口径的历史记录已过时。** 本仓库语义扫雷中同条款集另有 `4f6a519031f4` 被判
`DISPROVED_FALSE_POSITIVE`，其理由之一是「《放射性污染防治法》等行政处罚兜底」；但
《生态环境法典》第 1242 条（2026-08-15 施行）已明文废止《中华人民共和国放射性污染防治法》
（仓内骨架 `CnLawNational/N/Ecology/S001/Part017.lean` i_2072：「本法自2026年8月15日起
施行」并列举「《中华人民共和国放射性污染防治法》……同时废止」）。按现行法典核对：
第 1197 条把「未经核设施安全许可，核设施营运单位擅自进行核设施的选址、建造、运行、
退役等活动」转致《核安全法》追究法律责任，主体仍限定为核设施营运单位（`Part016.lean`
i_2013）；第 1203 条对未经许可从事贮存、处理和处置放射性废物活动设行政处罚，执法主体为
「省级以上人民政府生态环境主管部门」（第 642 条：`Part009.lean` i_1074–i_1076；
第 1203 条：`Part016.lean` i_2021–i_2022）。二者均未把第 79 条的主体限定补齐为
「任何单位」，故旧「法外兜底」理由不能继续原样沿用，须按现行法典重新评估；本模块仍只就
本法罚则内部建模，不否认该争点，也不据旧记录作已证伪主张。

修补口径（`patchedRenewalDeadlineMonth` 取下界 12 个月）为本模块的修法候选，不是现行法条文。

Claim：GitHub issue #1249（https://github.com/lean-cn-law/lean-cn-law/issues/1249）。
-/

namespace CnLaw.Semantics.NuclearSafetyCore

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

/-! ## A 组 — 第 27、28 条：运行许可证有效期与续期申请截止（届满前五年） -/

/-- 第 27 条第 3 款逐字文本（骨架 i_53）：
「核设施运行许可证的有效期为设计寿期。在有效期内，国务院核安全监督管理部门可以根据法律、
行政法规和新的核安全标准的要求，对许可证规定的事项作出合理调整。」 -/
@[legal_model]
def renewalDeadlineMonth (designLifeMonths : Nat) : Int := (designLifeMonths : Int) - 60

/-- 第 28 条逐字文本（骨架 i_55）：
「核设施运行许可证有效期届满需要继续运行的，核设施营运单位应当于有效期届满前五年，
向国务院核安全监督管理部门提出延期申请，并对其是否符合核安全标准进行论证、验证，
经审查批准后，方可继续运行。」
建模约定：月份为整数，签发月为 0，设计寿期即有效期（月），续期申请截止 = 届满 − 60 个月。 -/
@[legal_model]
def renewalWindowFeasible (designLifeMonths : Nat) : Bool := decide (0 ≤ renewalDeadlineMonth designLifeMonths)

/-- 修法候选补丁（非现行法）：截止月下界 12 个月，即有效期开始后至少留 12 个月窗口。 -/
@[legal_auxiliary "修法候选补丁口径，非现行法条文，不承载现行法律判断"]
def patchedRenewalDeadlineMonth (designLifeMonths : Nat) : Int := max 12 (renewalDeadlineMonth designLifeMonths)

/-- `inScope` 表示已确认该许可证适用第 28 条续期规则，由外部认定。 -/
@[legal_auxiliary "外部事实输入记录：设计寿期与适用范围认定"]
structure LicenceFacts where
  designLifeMonths : Nat
  inScope : Bool
  deriving Repr, DecidableEq

/-- 适用范围内才给出续期申请截止月；范围外为 `none`。 -/
@[legal_model]
def renewalDeadline (f : LicenceFacts) : Option Int :=
  if f.inScope then some (renewalDeadlineMonth f.designLifeMonths) else none

/-- 设计寿期不足 60 个月时，届满前五年的申请截止落在签发之前（时间窗为空）。 -/
theorem art28_deadline_before_issuance_of_short_life (designLifeMonths : Nat)
    (h : designLifeMonths < 60) :
    renewalDeadlineMonth designLifeMonths < 0 := by
  unfold renewalDeadlineMonth
  omega

/-- 续期窗口可行（截止月不早于签发月 0）当且仅当设计寿期至少 60 个月。 -/
theorem art28_feasible_iff_at_least_60 (x : Nat) :
    (0 ≤ renewalDeadlineMonth x) ↔ 60 ≤ x := by
  unfold renewalDeadlineMonth
  omega

/-- 悬崖算例：36 个月寿期截止为 −24（签发前两年，不可行），60 个月恰为 0，61 个月为 1，
600 个月（50 年）为 540；补丁口径下 36 个月回拉到 12，600 个月不变；
范围外（`inScope = false`）无截止月。 -/
theorem art28_cliff_concrete :
    renewalDeadlineMonth 36 = -24 ∧ renewalDeadlineMonth 60 = 0 ∧ renewalDeadlineMonth 61 = 1 ∧
    renewalDeadlineMonth 600 = 540 ∧ renewalWindowFeasible 36 = false ∧ renewalWindowFeasible 60 = true ∧
    patchedRenewalDeadlineMonth 36 = 12 ∧ patchedRenewalDeadlineMonth 600 = 540 ∧
    renewalDeadline ⟨36, true⟩ = some (-24) ∧ renewalDeadline ⟨36, false⟩ = none := by
  decide

/-- 补丁截止月恒不早于签发月 0。 -/
@[legal_auxiliary "修法候选口径的性质证明，非现行法结论"]
theorem art28_patched_not_before_issuance (x : Nat) :
    0 ≤ patchedRenewalDeadlineMonth x := by
  unfold patchedRenewalDeadlineMonth
  omega

/-- 寿期至少 72 个月时，补丁截止月与现行口径截止月一致（不改变长寿期情形）。 -/
@[legal_auxiliary "修法候选口径的桥接性质证明，非现行法结论"]
theorem art28_patched_agrees_long_life (x : Nat) (h : 72 ≤ x) :
    patchedRenewalDeadlineMonth x = renewalDeadlineMonth x := by
  unfold patchedRenewalDeadlineMonth renewalDeadlineMonth
  omega

/-- 寿期至少 12 个月时，补丁截止月不超过有效期终点（仍在有效期内）。 -/
@[legal_auxiliary "修法候选口径的性质证明，非现行法结论"]
theorem art28_patched_within_validity (x : Nat) (h : 12 ≤ x) :
    patchedRenewalDeadlineMonth x ≤ (x : Int) := by
  unfold patchedRenewalDeadlineMonth renewalDeadlineMonth
  omega

/-- 无续期截止月当且仅当该许可证不在第 28 条适用范围内。 -/
theorem art28_renewalDeadline_none_iff (f : LicenceFacts) :
    renewalDeadline f = none ↔ f.inScope = false := by
  unfold renewalDeadline
  cases hf : f.inScope <;> simp

/-- 有续期截止月当且仅当该许可证在第 28 条适用范围内；此时截止月即设计寿期减 60。
与 `art28_renewalDeadline_none_iff` 合成 `Option` 两支的完整全称刻画。 -/
theorem art28_renewalDeadline_some_iff (f : LicenceFacts) :
    renewalDeadline f = some (renewalDeadlineMonth f.designLifeMonths) ↔ f.inScope = true := by
  unfold renewalDeadline
  cases hf : f.inScope <;> simp

/-! ## B 组 — 第 93、79、85 条：核设施营运单位定义、罚则主语与直接罚则对照 -/

/-- 第 93 条第 4 款逐字文本（骨架 i_173）：
「核设施营运单位，是指在中华人民共和国境内，申请或者持有核设施安全许可证，
可以经营和运行核设施的单位。」
第 79 条条首逐字文本（骨架 i_154，仅条首，列举情形项文在骨架中未展开）：
「违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，
处一百万元以上五百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿；有违法所得的，
没收违法所得；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，
指定有能力的单位代为履行，所需费用由污染者承担；对直接负责的主管人员和其他直接责任人员，
处五万元以上二十万元以下的罚款：」
条首主语确为「核设施营运单位」，与第 93 条定义衔接。骨架 Part002 只收该条首、四项列举
项文未展开；其第（一）项行为构成「未经许可，从事核设施建造、运行或者退役等活动的」，
第 93 条定义文本已另行对照全国人大法律法规数据库官本逐字核对（本法 flk.npc.gov.cn 条目
`2c909fdd678bf17901678bf8592a0a19`，2026-12-12 检索）。`unlicensedConstructionOrOperation`
对应该第（一）项行为的外部认定参数。 -/
@[legal_auxiliary "外部事实输入记录：境内、申请/持有许可、经营运行能力与无证行为的事实认定"]
structure OperatorFacts where
  inTerritory : Bool
  appliedOrHoldsLicence : Bool
  capableOfOperation : Bool
  unlicensedConstructionOrOperation : Bool
  deriving Repr, DecidableEq

/-- 第 93 条定义的合取刻画：境内、申请或持有许可证、可以经营和运行核设施。
「的单位」头名词折叠于外部认定（与 `ScopeFacts` 的折叠说明同风格）：`inTerritory` 覆盖
「在中华人民共和国境内」、`appliedOrHoldsLicence` 覆盖「申请或者持有核设施安全许可证」、
`capableOfOperation` 覆盖「可以经营和运行核设施」，三字段均由外部认定，模型只刻画
条件组合。 -/
@[legal_model]
def isNuclearOperator (f : OperatorFacts) : Bool :=
  f.inTerritory && f.appliedOrHoldsLicence && f.capableOfOperation

/-- 第 79 条罚则主语 = 核设施营运单位，且行为属于列举情形之一（此处以
`unlicensedConstructionOrOperation` 为外部认定的列举情形成员参数）。 -/
@[legal_model]
def art79Punishable (f : OperatorFacts) : Bool :=
  isNuclearOperator f && f.unlicensedConstructionOrOperation

/-- 第 85 条事实输入（外部认定）：是否未经许可持有核材料。 -/
@[legal_auxiliary "外部事实输入记录：未经许可持有核材料的事实认定"]
structure Art85Facts where
  unlicensedHolding : Bool
  deriving Repr, DecidableEq

/-- 第 85 条逐字文本（骨架 i_160）：
「违反本法规定，未经许可持有核材料的，由国务院核工业主管部门没收非法持有的核材料，
并处十万元以上五十万元以下的罚款；有违法所得的，没收违法所得。」
该条主语不是第 93 条定义的核设施营运单位，而是直接以未经许可持有核材料为构成。
`art85Penalizes` 即该构成要件的合取刻画（单要件）；数额见
`NuclearSafetyPenalties.fineRangeFen 85`。 -/
@[legal_model]
def art85Penalizes (f : Art85Facts) : Bool := f.unlicensedHolding

/-- 第 85 条可罚当且仅当存在未经许可持有核材料的事实。 -/
theorem art85_penalizes_iff (f : Art85Facts) :
    art85Penalizes f = true ↔ f.unlicensedHolding = true := by
  simp [art85Penalizes]

/-- 从未申请或持有许可证者按第 93 条定义永远不是核设施营运单位——也因此落在
第 79 条以「核设施营运单位」为罚则主语的条首之外。 -/
theorem art93_never_applied_not_operator (f : OperatorFacts)
    (h : f.appliedOrHoldsLicence = false) :
    isNuclearOperator f = false := by
  simp [isNuclearOperator, h]

/-- 第 79 条可罚当且仅当行为人是核设施营运单位且其行为属于列举情形。 -/
theorem art79_punishable_iff (f : OperatorFacts) :
    art79Punishable f = true ↔ isNuclearOperator f = true ∧ f.unlicensedConstructionOrOperation = true := by
  simp [art79Punishable]

/-- 差距见证：境内、可运行、从事无证建设或运行，但从未申请或持有许可证者——
不是核设施营运单位，第 79 条不可罚；而持照营运者同行为可罚；
第 85 条则直接以未经许可持有核材料为构成（对照组）。 -/
theorem art79_operator_gap_concrete :
    isNuclearOperator ⟨true, false, true, true⟩ = false ∧
    art79Punishable ⟨true, false, true, true⟩ = false ∧
    isNuclearOperator ⟨true, true, true, true⟩ = true ∧
    art79Punishable ⟨true, true, true, true⟩ = true ∧
    art85Penalizes ⟨true⟩ = true := by
  decide

/-- 从未申请或持有许可证者在**任何**其余事实组合下都不落入第 79 条条首：全称形式钉定
「第 79 条可罚 ⇒ 已申请或持有许可证」。第 85 条的罚则（`art85Penalizes`）不经本定义
判定，二者的对照见 `art79_operator_gap_concrete` 的算例。 -/
theorem art79_never_applied_not_punishable (f : OperatorFacts)
    (h : f.appliedOrHoldsLicence = false) :
    art79Punishable f = false := by
  simp [art79Punishable, isNuclearOperator, h]

/-! ## C 组 — 第 66、75、77 条：征求意见并反馈义务与罚则覆盖

第 66 条第 1 款逐字文本（骨架 i_133）：
「核设施营运单位应当就涉及公众利益的重大核安全事项通过问卷调查、听证会、论证会、座谈会，
或者采取其他形式征求利益相关方的意见，并以适当形式反馈。」
第 66 条第 2 款（i_134）将同一义务课以核设施所在地省级人民政府。两条义务的主体不同，
对应的罚则列举项主体亦不同：第 75 条第（三）项针对省级政府一侧（处分），第 77 条
第（五）项针对营运单位一侧（责令改正、警告、罚款），本组按主体分列建模，不混用。
`consulted` 与 `feedbackGiven` 均为外部认定事实。
第 75 条条首（i_150）：「违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接
责任人员依法给予处分：」；第 77 条条首（i_152）：「违反本法规定，有下列情形之一的，由国务院
核安全监督管理部门或者其他有关部门责令改正，给予警告；情节严重的，处二十万元以上一百万元
以下的罚款；拒不改正的，责令停止建设或者停产整顿：」
两条罚则在骨架中只收条首、列举情形项文未展开；经官本（全国人大法律法规数据库）逐字
核对：第 75 条第（三）项「核设施所在地省、自治区、直辖市人民政府未就影响公众利益的
重大核安全事项征求利益相关方意见的」、第 77 条第（五）项「核设施营运单位未就涉及公众
利益的重大核安全事项征求利益相关方意见的」——两项均只及“未征求意见”，未及以适当形式
反馈。故本组只按该两项文义建模「未征求意见」这一触发条件，不据此推出整条第 75、77 条
罚则均不覆盖「已征求但未反馈」；反馈缺位是否由其他列举项或配套规范补足待法学复核
（interpretiveGap 候选），本模块不作整条覆盖结论。
已核验范围限定：官本第 75 条共六项（均系国家机关及其工作人员情形）、第 77 条共五项
（未设置核设施纵深防御体系、未建立或未实施质量保证体系、未按要求控制辐射照射剂量、
未建立核安全经验反馈体系、未就涉及公众利益的重大核安全事项征求利益相关方意见），
无一项及「未以适当形式反馈」——即官本第 75 条六项、第 77 条五项已逐条核对，均不及
反馈缺位。但本模型只把第 75 条第（三）项与第 77 条第（五）项显式建模为触发谓词，其余列举项
仅作核对记录、不在模型中展开，故不据整条枚举外推任何结论。 -/

/-- 第 66 条义务的主体：第 1 款核设施营运单位，第 2 款核设施所在地省级人民政府。
两条罚则中与「未征求意见」直接对应的列举项亦分属不同主体：第 75 条第（三）项针对
省级政府一侧（处分），第 77 条第（五）项针对营运单位一侧（责令改正、警告、罚款），
不混用。 -/
@[legal_model, legal_non_action]
inductive ConsultationSubject where
  | operator
  | provincialGovernment
  deriving Repr, DecidableEq

/-- 第 66 条征求意见并反馈的事实参数（均外部认定）：
`subject` 为主体；`consulted` 是否已征求利益相关方意见；`feedbackGiven` 是否已以
适当形式反馈。 -/
@[legal_auxiliary "外部事实输入记录：主体、征求与反馈事实认定"]
structure ConsultationFacts where
  subject : ConsultationSubject
  consulted : Bool
  feedbackGiven : Bool
  deriving Repr, DecidableEq

/-- 第 66 条合规 = 已征求利益相关方意见且已以适当形式反馈。 -/
@[legal_model]
def art66Compliant (f : ConsultationFacts) : Bool :=
  f.consulted && f.feedbackGiven

/-- 第 75 条第（三）项列举项的触发条件（仅省级政府一侧）：
「核设施所在地省、自治区、直辖市人民政府未就影响公众利益的重大核安全事项征求
利益相关方意见的」。仅及「未征求」，未及「未反馈」。 -/
@[legal_model]
def art75Item3Triggered (f : ConsultationFacts) : Bool :=
  match f.subject with
  | .provincialGovernment => !f.consulted
  | .operator => false

/-- 第 77 条第（五）项列举项的触发条件（仅营运单位一侧）：
「核设施营运单位未就涉及公众利益的重大核安全事项征求利益相关方意见的」。
仅及「未征求」，未及「未反馈」。 -/
@[legal_model]
def art77Item5Triggered (f : ConsultationFacts) : Bool :=
  match f.subject with
  | .operator => !f.consulted
  | .provincialGovernment => false

/-- 两个已核列举项（第 75 条第（三）项 / 第 77 条第（五）项）的触发并集。
**限定**：本谓词只刻画这两项列举项的触发条件，不表示第 75、77 条整体罚则的覆盖范围，
也不表示「已征求但未反馈」不受任何罚则约束（其他列举项与其他规范未在本模块核验）。 -/
@[legal_model]
def art75Art77ListedItemTriggered (f : ConsultationFacts) : Bool :=
  art75Item3Triggered f || art77Item5Triggered f

/-- 第 66 条合规当且仅当征求与反馈两项均已完成。 -/
theorem art66_compliant_iff (f : ConsultationFacts) :
    art66Compliant f = true ↔ f.consulted = true ∧ f.feedbackGiven = true := by
  obtain ⟨s, c, fb⟩ := f
  cases s <;> cases c <;> cases fb <;> simp [art66Compliant]

/-- 主体分列之一：营运单位一侧不会触发第 75 条第（三）项（该项主体是省级政府）。 -/
theorem art66_art75_item3_operator_never (f : ConsultationFacts)
    (h : f.subject = ConsultationSubject.operator) :
    art75Item3Triggered f = false := by
  obtain ⟨s, c, fb⟩ := f
  cases s <;> simp_all [art75Item3Triggered]

/-- 主体分列之二：省级政府一侧不会触发第 77 条第（五）项（该项主体是营运单位）。 -/
theorem art66_art77_item5_provincial_never (f : ConsultationFacts)
    (h : f.subject = ConsultationSubject.provincialGovernment) :
    art77Item5Triggered f = false := by
  obtain ⟨s, c, fb⟩ := f
  cases s <;> simp_all [art77Item5Triggered]

/-- 两项列举项义务主体不同：同一主体不可能同时落入两项（省级政府不会触发营运单位一侧、
营运单位不会触发省级政府一侧）。**限定**：这不意味着两类主体不能就同一咨询事项各自违反
各自义务；本定理只钉定「主体不混用」。 -/
theorem art66_listed_items_subjects_disjoint (f : ConsultationFacts) :
    ¬(art75Item3Triggered f = true ∧ art77Item5Triggered f = true) := by
  obtain ⟨s, c, fb⟩ := f
  cases s <;> cases c <;> simp [art75Item3Triggered, art77Item5Triggered]

/-- 已核列举项只在「未征求意见」时触发：两项均以未征求为触发条件。 -/
theorem art66_listed_items_require_unconsulted (f : ConsultationFacts)
    (h : art75Art77ListedItemTriggered f = true) :
    f.consulted = false := by
  obtain ⟨s, c, fb⟩ := f
  cases s <;> cases c <;> cases fb <;> simp_all [art75Art77ListedItemTriggered,
    art75Item3Triggered, art77Item5Triggered]

/-- 反馈缺口见证：已征求但未反馈——不合规，且两个已核列举项均不触发。
本定理**不**推出整条第 75、77 条罚则均不覆盖（见文件头范围限定）。 -/
theorem art66_feedback_gap (f : ConsultationFacts) (hc : f.consulted = true)
    (hf : f.feedbackGiven = false) :
    art66Compliant f = false ∧ art75Art77ListedItemTriggered f = false := by
  obtain ⟨s, c, fb⟩ := f
  cases s <;> cases c <;> cases fb <;> simp_all [art66Compliant,
    art75Art77ListedItemTriggered, art75Item3Triggered, art77Item5Triggered]

/-- 凡落入两个已核列举项者，必然不合规（列举项触发 ⇒ 不合规）；反之不成立，
前条反馈缺口即为不合规但两项均不触发的反例。 -/
theorem art66_listed_item_implies_noncompliant (f : ConsultationFacts)
    (h : art75Art77ListedItemTriggered f = true) :
    art66Compliant f = false := by
  obtain ⟨s, c, fb⟩ := f
  cases s <;> cases c <;> cases fb <;> simp_all [art66Compliant,
    art75Art77ListedItemTriggered, art75Item3Triggered, art77Item5Triggered]

/-- Main.lean 演示输出入口（可执行演示入口，可由 Main 接入调用；本专题 PR 不修改 Main.lean）：A 组 36/60/600 个月悬崖、
B 组营运单位差距见证、C 组反馈缺口算例。 -/
@[legal_auxiliary "可执行演示输出，不承载法律判断"]
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第27/28条运行许可证续期悬崖与第93/79/85、66/75/77条核心候选"
  IO.println s!"    - A组 寿期36/60/61/600个月的截止月(签发月=0): {renewalDeadlineMonth 36} / {renewalDeadlineMonth 60} / {renewalDeadlineMonth 61} / {renewalDeadlineMonth 600}; 窗口可行(36/60): {renewalWindowFeasible 36} / {renewalWindowFeasible 60}; 补丁截止(36/600): {patchedRenewalDeadlineMonth 36} / {patchedRenewalDeadlineMonth 600}"
  IO.println s!"    - B组 未申请未持证的建设者(境内/可运行/无证行为): 是营运单位={isNuclearOperator ⟨true, false, true, true⟩} / 第79条可罚={art79Punishable ⟨true, false, true, true⟩}; 持照营运者同行为: 是营运单位={isNuclearOperator ⟨true, true, true, true⟩} / 第79条可罚={art79Punishable ⟨true, true, true, true⟩}; 第85条未经许可持材罚则={art85Penalizes ⟨true⟩}"
  IO.println s!"    - C组 营运单位已征求未反馈: 合规={art66Compliant ⟨ConsultationSubject.operator, true, false⟩} / 第75(3)项触发={art75Item3Triggered ⟨ConsultationSubject.operator, true, false⟩} / 第77(5)项触发={art77Item5Triggered ⟨ConsultationSubject.operator, true, false⟩}; 省级政府未征求: 第75(3)项触发={art75Item3Triggered ⟨ConsultationSubject.provincialGovernment, false, false⟩} / 第77(5)项触发={art77Item5Triggered ⟨ConsultationSubject.provincialGovernment, false, false⟩}"


/-! ## 法源与解释绑定

第 27、28、66、79、85、93 条逐字原文取自仓内骨架：`Part001.lean`（i_53、i_55）与
`Part002.lean`（i_133、i_134、i_154、i_160、i_173）；第 75 条第（三）项与第 77 条第（五）项
骨架只收条首，列举项按全国人大法律法规数据库官本补入（见模块头注）。
条项定位约定：`paragraph` 字段为「款」级；条文内的「项」按 `"款号（项号）"` 记，
如第 75 条第 1 款第（三）项记作 `"1（三）"`，所引项文保留官方项号与句末标点。 -/

@[legal_source] def art27p3 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 27, "3"⟩, "核设施运行许可证的有效期为设计寿期。在有效期内，国务院核安全监督管理部门可以根据法律、行政法规和新的核安全标准的要求，对许可证规定的事项作出合理调整。"⟩
@[legal_source] def art28p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 28, "1"⟩, "核设施运行许可证有效期届满需要继续运行的，核设施营运单位应当于有效期届满前五年，向国务院核安全监督管理部门提出延期申请，并对其是否符合核安全标准进行论证、验证，经审查批准后，方可继续运行。"⟩
@[legal_source] def art93p4 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 93, "4"⟩, "核设施营运单位，是指在中华人民共和国境内，申请或者持有核设施安全许可证，可以经营和运行核设施的单位。"⟩
@[legal_source] def art79p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 79, "1"⟩, "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，处一百万元以上五百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿；有违法所得的，没收违法所得；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担；对直接负责的主管人员和其他直接责任人员，处五万元以上二十万元以下的罚款："⟩
@[legal_source] def art85p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 85, "1"⟩, "违反本法规定，未经许可持有核材料的，由国务院核工业主管部门没收非法持有的核材料，并处十万元以上五十万元以下的罚款；有违法所得的，没收违法所得。"⟩
@[legal_source] def art66p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 66, "1"⟩, "核设施营运单位应当就涉及公众利益的重大核安全事项通过问卷调查、听证会、论证会、座谈会，或者采取其他形式征求利益相关方的意见，并以适当形式反馈。"⟩
@[legal_source] def art66p2 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 66, "2"⟩, "核设施所在地省、自治区、直辖市人民政府应当就影响公众利益的重大核安全事项举行听证会、论证会、座谈会，或者采取其他形式征求利益相关方的意见，并以适当形式反馈。"⟩
@[legal_source] def art75p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 75, "1"⟩, "违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接责任人员依法给予处分："⟩
@[legal_source] def art75p3 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 75, "1.3"⟩, "（三）核设施所在地省、自治区、直辖市人民政府未就影响公众利益的重大核安全事项征求利益相关方意见的；"⟩
@[legal_source] def art77p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 77, "1"⟩, "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门或者其他有关部门责令改正，给予警告；情节严重的，处二十万元以上一百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿："⟩
@[legal_source] def art77p5 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2018-01-01", 77, "1.5"⟩, "（五）核设施营运单位未就涉及公众利益的重大核安全事项征求利益相关方意见的。"⟩

@[legal_model] def modelArt27p3 : LegalModel (Nat → Int) := LegalModel.mk
  { source := art27p3
    methods := [.literal, .systematic]
    supporting := [⟨art28p1, .relatedProvision, "第28条以届满前五年为延期申请期"⟩]
    conclusion := "运行许可证有效期等于设计寿期；以月计、发证月为零时，第28条「届满前五年」的申请截止月为设计寿期减六十。"
    scopeNote := "只把第27条第3款与第28条衔接为月度截止；设计寿期的具体核定属外部事实。"
    assumptions := ["一年按十二个月折算；寿期与有效期为同一区间。"]
    externalFacts := ["设计寿期与发证时点。"] } renewalDeadlineMonth

@[legal_model] def modelRenewalWindow : LegalModel (Nat → Bool) := LegalModel.mk
  { source := art28p1
    methods := [.literal]
    conclusion := "续期申请窗口可行当且仅当设计寿期不少于六十个月，即截止月不早于发证月。"
    scopeNote := "仅判断窗口在时间上是否可行；不判断实体条件是否满足，也不主张短寿期设施实际存在。"
    assumptions := ["发证月为零。"]
    externalFacts := ["设计寿期。"] } renewalWindowFeasible

@[legal_model] def modelRenewalDeadline : LegalModel (LicenceFacts → Option Int) := LegalModel.mk
  { source := art28p1
    methods := [.literal]
    conclusion := "适用第28条的许可证给出续期截止月，范围外不给截止月；截止月即设计寿期减六十。"
    scopeNote := "适用范围由外部认定；不在范围内的许可证不推定适用第28条。"
    assumptions := ["范围为外部事实。"]
    externalFacts := ["是否在适用范围内、设计寿期。"] } renewalDeadline

@[legal_model] def modelArt93p4 : LegalModel (OperatorFacts → Bool) := LegalModel.mk
  { source := art93p4
    methods := [.literal]
    conclusion := "核设施营运单位为境内、申请或者持有核设施安全许可证、可以经营和运行核设施的单位，三要件合取。"
    scopeNote := "仅界定第93条第4款用语；「的单位」头名词折叠于外部认定，不另设字段。"
    assumptions := ["三要件均由外部认定。"]
    externalFacts := ["境内、许可申请/持有、经营运行能力。"] } isNuclearOperator

@[legal_model] def modelArt79 : LegalModel (OperatorFacts → Bool) := LegalModel.mk
  { source := art79p1
    methods := [.literal, .systematic]
    supporting := [⟨art93p4, .relatedProvision, "条首主语「核设施营运单位」按第93条第4款定义"⟩,
                   ⟨art85p1, .relatedProvision, "第85条对照：未经许可持有核材料不以营运单位为限"⟩]
    conclusion := "第79条条首把可罚主体限定为核设施营运单位；从未申请或持有许可证者不落入条首，即使实施无证建造、运行等行为。"
    scopeNote := "结论仅限本法罚则内部与第79条条首；法外救济与其他罚则不因此否定。定性为 legislativeDefect 候选（语义扫雷 `eca9ced0b90d`；同条款集另有 `4f6a519031f4` 被判假阳性），待法学复核，非已确认缺陷。"
    assumptions := ["列举情形之一由外部认定（此处以无证建造运行行为为例）。"]
    externalFacts := ["营运单位身份与列举情形。"] } art79Punishable

@[legal_model] def modelArt66 : LegalModel (ConsultationFacts → Bool) := LegalModel.mk
  { source := art66p1
    methods := [.literal, .systematic]
    supporting := [⟨art66p2, .relatedProvision, "第2款对省级政府的同构义务"⟩]
    conclusion := "第66条合规为「已征求利益相关方意见」与「已以适当形式反馈」两要件合取；两要件缺一即不合规。"
    scopeNote := "只刻画第66条义务结构；两条罚则列举项是否覆盖反馈缺位另行判断。"
    assumptions := ["征求与反馈事实由外部认定。"]
    externalFacts := ["主体、征求方式与反馈形式。"] } art66Compliant

@[legal_model] def modelArt75p3 : LegalModel (ConsultationFacts → Bool) := LegalModel.mk
  { source := art75p3
    methods := [.literal, .systematic]
    supporting := [⟨art75p1, .relatedProvision, "条首：有列举情形之一的，对直接负责的主管人员和其他直接责任人员依法给予处分"⟩]
    conclusion := "第75条第（三）项只针对核设施所在地省级政府未征求意见的情形；处分对象与后果取自同条条首，本模型只刻画该项触发条件。"
    scopeNote := "仅该项列举项的触发条件；不推出第75条其余列举项或整条罚则的覆盖范围。"
    assumptions := ["主体为省级政府。"]
    externalFacts := ["是否已征求意见。"] } art75Item3Triggered

@[legal_model] def modelArt77p5 : LegalModel (ConsultationFacts → Bool) := LegalModel.mk
  { source := art77p5
    methods := [.literal, .systematic]
    supporting := [⟨art77p1, .relatedProvision, "条首：责令改正、警告、情节严重处罚款、拒不改正责令停建停产整顿"⟩]
    conclusion := "第77条第（五）项只针对核设施营运单位未征求意见的情形；处罚种类与幅度取自同条条首，本模型只刻画该项触发条件。"
    scopeNote := "仅该项列举项的触发条件；不推出第77条其余列举项或整条罚则的覆盖范围。"
    assumptions := ["主体为核设施营运单位。"]
    externalFacts := ["是否已征求意见。"] } art77Item5Triggered

@[legal_model] def modelArt75Art77Listed : LegalModel (ConsultationFacts → Bool) := LegalModel.mk
  { source := art75p3
    methods := [.literal, .systematic]
    supporting := [⟨art77p5, .relatedProvision, "第77条第（五）项营运单位一侧"⟩]
    conclusion := "两项已核列举项的触发并集：任一主体未征求意见时触发对应一项；已征求但未反馈时两项均不触发。"
    scopeNote := "仅这两项列举项的并集，不代表第75、77条整条罚则的覆盖范围，也不表示反馈缺位不受任何规范约束。"
    assumptions := ["两项列举项为已逐字核对的限定范围。"]
    externalFacts := ["主体与征求事实。"] } art75Art77ListedItemTriggered

@[legal_model] def modelArt85 : LegalModel (Art85Facts → Bool) := LegalModel.mk
  { source := art85p1
    methods := [.literal]
    conclusion := "第85条以「未经许可持有核材料」为构成，由国务院核工业主管部门没收非法持有的核材料并处罚款；该条主语不是第93条定义的核设施营运单位。"
    scopeNote := "只核验第85条构成与处罚机关；罚款区间另见 `NuclearSafetyPenalties.fineRangeFen 85`，个案数额与情节不在本模型内。"
    assumptions := ["是否未经许可持有核材料由外部认定。"]
    externalFacts := ["未经许可持有核材料的事实。"] } art85Penalizes

/-! ### 第 66 条义务主体的枚举绑定（营运单位 / 省级政府） -/

@[legal_model] def consultationSubjects : List ConsultationSubject :=
  [.operator, .provincialGovernment]

@[legal_model] def consultationSubjectBinding : LegalModel (List ConsultationSubject) :=
  ⟨{ source := art66p1
     methods := [.literal, .systematic]
     supporting := [⟨art66p2, .relatedProvision, "第2款把同构义务课于省级政府"⟩]
     conclusion := "第66条两项义务分别由核设施营运单位（第1款）与核设施所在地省级政府（第2款）承担。"
     scopeNote := "只绑定第66条义务主体，不判断个案中主体的实际归属。"
     assumptions := ["主体归属由外部事实认定。"]
     externalFacts := ["义务主体是营运单位还是省级政府。"] }, consultationSubjects⟩

@[legal_model] def consultationSubjectMapping :
    LegalModel.EnumerationMapping consultationSubjectBinding :=
  { entries := [("核设施营运单位", [.operator]),
                ("省、自治区、直辖市人民政府", [.provincialGovernment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.NuclearSafetyCore

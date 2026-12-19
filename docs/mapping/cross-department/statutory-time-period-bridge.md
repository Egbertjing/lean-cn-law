# 法条与 Lean 4 声明映射：跨部门法定期间精确公历接入桥接（`TimePeriod` 内核落地）

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。

## 通用法律公历内核（`CnLaw/Kernel/TimePeriod.lean`，#1311）跨三部门五专题落地与精确期间对照（跟踪 #1641）

本专题模块 [`CnLaw/Semantics/Shared/StatutoryTimePeriodBridge.lean`](../../../CnLaw/Semantics/Shared/StatutoryTimePeriodBridge.lean) 在**不修改既有模块任何公开签名**的前提下，将通用公历期间内核 `CnLaw.Kernel.TimePeriod`（#1311）对接至民法商法、行政法、诉讼与非诉讼程序法三大部门的五部已核验法规专题，并通过[精确期间对照定理](../../../scripts/norm_verify_witnesses.lean#L194-L267)核验 #1641「对齐精确期间与开放条件」检查项（完整保留既有 `180` 日旧模型告警对照，同时证明精确公历模型零单位错配与兜底要件防静默否定）。所有定理均为纯 Lean 4.36.0 内核证明，零 `sorry`、零自定义公理。

### 一、全称公历跨度定理：为什么固定日数近似必然产生系统性偏差

| 期间长度与固定日数近似 | 纯内核全称定理与数学结论 | 典型公历见证 | Lean 公开定理（`CnLaw.Semantics.StatutoryTimePeriodBridge.*`） |
|---|---|---|---|
| **六个月** vs. `180` 日近似 | 对**任意**有效公历起算日 `d`，按公历加六个月（`addMonthsClamped? d 6`）的序数日差恒落在 **`[181, 184]`** 闭区间内——**100% 严格大于 `180` 日**，无一例外；经法定节假日顺延后亦恒严格大于 `180` 日。 | `2023-01-31 → 2023-07-31`（**181 日**）；`2024-03-11 → 2024-09-11`（**184 日**） | `addMonthsClamped_six_months_ordinal_bounds`、`six_calendar_months_never_180_days`、`computePeriodEnd_six_months_strictly_exceeds_180` |
| **三个月** vs. `90` 日近似 | 对任意有效公历起算日，加三个月的序数日差落在 **`[89, 92]`** 区间——相对 `90` 日近似会在**偏长与偏短两个方向**同时失准。 | `2023-01-31 → 2023-04-30`（**89 日**，短于 90 日）；`2023-07-01 → 2023-10-01`（**92 日**，长于 90 日） | `addMonthsClamped_three_months_ordinal_bounds`、`statutory_time_period_bridge_concrete_regression` |
| **一年 / 二年 / 五年** vs. `365 / 730 / 1825` 日平年近似 | 全称界定公历跨度：一年 ∈ `[365, 366]` 日、二年 ∈ `[730, 731]` 日、五年 ∈ `[1825, 1827]` 日；跨闰日时平年近似提前 1–2 日截断法定期间。 | `2023-03-11 + 2年 = 2025-03-11`（**731 日**）；`2021-03-11 + 5年 = 2026-03-11`（**1,826 日**） | `addYearsClamped_one_year_ordinal_bounds`、`addYearsClamped_two_years_ordinal_bounds`、`addYearsClamped_five_years_ordinal_bounds` |

### 二、三大部门五专题精确公历接入与对照

| 部门法与规范依据 | 对接既有模块与核验边界 | Lean 公开声明与定理（`CnLaw.Semantics.StatutoryTimePeriodBridge.*`） |
|---|---|---|
| **民法商法**：《中华人民共和国民法典》（2020-05-28 通过，2021-01-01 施行）第 194、200–204 条 | 对接 `PrescriptionSuspensionWindow`、`ComparisonConditions.Residual` 与 `StatutoryTimePeriod`（#1641）：以精确公历 6 个月替代 `sixMonthsDays = 180`；将第 194 条第 1 款前四项与第（五）项兜底条款（`其他导致权利人不能行使请求权的障碍`）严格分离，未作个案认定时保持 `.undeterminedObstacle` 不静默归入未中止；全称证明消除日后的精确 6 个自然月宽限届满日恒严格晚于 `c + 180`。 | `Art194ExactInput`、`Art194ExactOutcome`、`evaluateArt194Exact`、`art194_exact_grace_strictly_exceeds_180_days`、`art194_exact_unassessed_residual_stays_undetermined` |
| **民法商法**：《中华人民共和国民法典》第 199、541 条（债权人撤销权一年/五年双除斥期间） | 对接 `CreditorRevocation`：采用精确公历一年（知道日）与五年（行为日）双上限取较小值，全称证明超过精确五年上限时对任意 `known : Option Ymd`（含未明与已明知道日，先于一年期查询短路截断）恒归消灭；同时明确 `knownDay = none` 为知悉日缺失/证据不足，全称证明五年上限内缺失知悉日 fail-closed 返回 `.undetermined`（不静默判为 `.timely`），并补齐五年上限内外对照算例（`2021-03-11` 行为、`2024-03-12` 行使时 `2022-03-10` 消灭 / `2023-06-07` 及时 / `none` 未定）及闰年分歧见证（`2021-03-11` 起算五年至 `2026-03-11` 共 1,826 日有效、而 1,825 日近似误判消灭）。 | `CreditorRevocationExactInput`、`evaluateCreditorRevocationExact`、`art541_exact_five_year_cap_extinguishes`、`art541_exact_missing_known_day_within_five_years_undetermined` |
| **民法商法**：《中华人民共和国票据法》（2004-08-28 修正施行）第 17 条（四项五档票据权利时效） | 对接 `BillLimitationPeriods`：将五类票据权利映射为精确公历 `PeriodSpec`（2 年 / 2 年 / 6 个月 / 6 个月 / 3 个月），全称证明第 17 条第 2、3 项两档 6 个月期限恒严格长于 180 日近似，并给出跨闰年 2 年 731 日（`2023-03-11 → 2025-03-11`）、6 个月 184 日（`2024-03-11 → 2024-09-11`）与 3 个月 89 日（`2023-01-31 → 2023-04-30`）三档见证。 | `billRightPeriodSpec`、`BillLimitationExactInput`、`evalBillLimitationExact`、`bill_six_month_exact_strictly_exceeds_approx` |
| **行政法**：《中华人民共和国行政处罚法》（2021-01-22 修订，2021-07-15 施行）第 36 条（二年/五年追责时效与连续违法起算位移） | 对接 `AdministrativePenaltyLimitation`：保留「法律另有规定」兜底 `none` 与连续/继续违法自行为终了日起算规则，并依部门法规则相对性默认 `.noRollover`（第 36 条无法定节假日顺延规定，避免向不利于相对人方向扩大追责期限）；全称证明公历跨度恰为 `730 / 1825` 日时与既有 `limitationVerdictContinuous` 完全一致，并证出跨 2024 闰年二年期（`2023-03-11 → 2025-03-11`，731 日）的分歧见证。 | `adminPenaltyPeriodSpec`、`evalAdminPenaltyLimitationExact`、`admin_penalty_exact_agrees_when_span_matches` |
| **程序法**：《中华人民共和国民事诉讼法》（2023-09-01 修正，2024-01-01 施行）第 85、212、213、215、216 条（再审 6 个月申请期与 3 个月审查期） | 对接 `CivilRetrialWindow`：直接将 `TimePeriod.computePeriodEnd` 算出的精确 6 个月/3 个月公历跨度与第 85 条第 3 款法定休假日顺延天数注入既有 `RetrialApplicationInput` / `RetrialReviewInput`；全称证明合算届满日精确等于公历调整后末日且 `sixMonthDays ∈ [181, 184]`，并结合国办发明电〔2023〕7号核验 2024 年五一假期顺延（`2023-11-01 + 6m = 2024-05-01 → 2024-05-06`，182 + 5 = 187 日）。 | `retrialApplicationExactInput`、`retrialReviewExactInput`、`retrialApplicationExactInput_deadline_exact`、`statutory_time_period_bridge_concrete_regression` |
| **跨层对照（`CnLawNormVerify`）**：《民法典》第 194 条第 1–2 款 `Norm`–`Semantics` 精确期间与兜底对照 | [精确期间对照定理](../../../scripts/norm_verify_witnesses.lean#L194-L267)、[民商法模块登记](../../../scripts/norm_verify_registrations.json#L512-L535)与 [`scripts/norm_verify_advisory.py`](../../../scripts/norm_verify_advisory.py)：保留对 180 日旧模型的单位差异提示，同时证明 `StatutoryTimePeriodBridge.evaluateArt194Exact` 与 `满六个月` 规范单位严格对齐（`disagreesAt = some false`）且保留第（五）项兜底未决态。 | `NormSemanticsPilot.ExactTimePeriod.art194p2_exact_bound_unit_aligned`、`art194p2_exact_strictly_exceeds_legacy_180`、`art194_exact_calendar_and_residual_witness` |

## 价格法定价目录层级、定价主体与越权定价责任（`CnLaw/Semantics/Economic/Price/PricingAuthority.lean`）

[形式化模型](../../../CnLaw/Semantics/Economic/Price/PricingAuthority.lean)

本专题依据《中华人民共和国价格法》（1997 年 12 月 29 日通过，1998 年 5 月 1 日施行，此后未修正，`cn_05_030`）第 19 条、第 20 条、第 22 条第 1 款、第 44 条、第 45 条、第 47 条第 2 款，把“谁制定定价目录”“谁按目录定价”“越权定价承担什么后果”三件事分开建。引文与固定镜像 `lexifina/china-law@8cfb75c` 逐字一致。全部 32 条公开定理通过 Lean 4.36.0 内核编译，公理依赖仅限 `{propext, Classical.choice, Quot.sound}`；条文引文、枚举与模型分别按 `@[legal_source]`、`@[legal_auxiliary]`、`@[legal_model]` 绑定。事实未核明时用三值 `FactStatus.undetermined` 保留，不强行判真假。

与在审专题互补，不重复建模：第 14、18、23、30、31、39、40、41 条见 #2247（`PriceConduct`），第 34、43 条见 #1817（`PriceInspection`），第 42 条见主干 `FixedFines.Economic`。

| 条文 | 待澄清之处 | 核心定理 |
|---|---|---|
| 第 19 条第 2、3 款 | 制定目录与审批分属不同机关：中央目录由国务院价格主管部门制定、国务院批准；地方目录由省级价格主管部门制定，本级人民政府审核同意，国务院价格主管部门审定。审核、审定机关不因此成为制定主体 | `only_state_council_price_dept_drafts_central`、`only_provincial_price_dept_drafts_local`、`central_catalog_iff`、`local_catalog_iff`、`provincial_approval_without_central_review_insufficient`、`provincial_government_approves_but_does_not_draft` |
| 第 19 条第 3 款 | 地方目录须“按照中央定价目录规定的定价权限和具体适用范围”制定；是否符合未核明时整体结论记为未定 | `unverified_central_scope_left_open` |
| 第 19 条第 4 款 | 明文禁止的是省级以下各级地方人民政府；该款未提政府部门，部门无权制定目录是因第 2、3 款未授权，而非本款明文禁止 | `banned_governments_also_ungranted`、`city_dept_ungranted_but_not_expressly_banned` |
| 第 20 条 | 三款列举三类定价主体，各须在相应目录范围内定价；中央部门定“重要的”商品和服务价格还须经国务院批准，重要性未核明又未经批准时记为未定 | `catalog_scope_is_necessary`、`important_central_price_needs_state_council`、`unclassified_importance_without_approval_left_open`、`state_council_approval_settles_importance` |
| 第 20 条第 3 款 | 市、县人民政府定价须同时具备省级人民政府授权与地方目录范围；乡级人民政府不在任何一款之列 | `city_county_pricing_iff`、`city_county_without_authorization_not_listed`、`township_never_listed` |
| 第 19 条第 4 款与第 20 条第 3 款 | 制定目录权与定价权分离：市、县人民政府不得制定目录，却可经授权定价 | `catalog_power_differs_from_pricing_power` |
| 第 20 条第 2、3 款 | 省级人民政府本身未被列为定价主体，却是第 3 款的授权机关 | `provincial_government_authorizes_but_is_not_listed` |
| 第 22 条第 1 款 | 价格、成本调查与听取意见两项程序缺一不可；与第 23 条听证是不同程序 | `pricing_procedure_iff` |
| 第 45 条 | 覆盖越权制定、调整价格与不执行法定干预、紧急措施三类行为；对机关只有责令改正（应当）和通报批评（可以），对责任人员依法给予处分，没有罚款、没收或吊销 | `article45_three_conducts`、`criticism_discretionary_correction_mandatory`、`no_property_sanction_against_government` |
| 第 45 条与第 20 条 | 未获授权的市、县定价、乡级定价落入第 45 条；第 20 条结论未定时第 45 条不当然成立；省级人民政府本身与市、县政府部门定价记为未定 | `unauthorized_city_pricing_triggers_45`、`authorized_city_pricing_not_45`、`township_pricing_triggers_45`、`open_pricing_question_no_automatic_45`、`unlisted_government_actor_left_open` |
| 第 44 条 | 责令改正与警告不以逾期为前提；罚款只在逾期不改正时“可以”适用；本法未设罚款数额或幅度 | `warning_does_not_wait_for_deadline`、`corrected_in_time_no_fine`、`article44_fine_iff`、`article44_sets_no_amount` |
| 第 47 条第 2 款 | 利率、汇率、保险费率、证券及期货价格五类明文不适用本法；其他价格是否适用仍按第 2 条判断 | `exclusion_iff` |

**规范边界与算例**：

- **制定目录权与定价权不是同一张表。** 某县人民政府自行编制本县定价目录，违反第 19 条第 4 款；同一县人民政府若取得省级人民政府授权，在地方定价目录范围内制定本地区执行的供水价格，则落入第 20 条第 3 款。两者在模型中分别由 `catalogBan` 与 `cityCountyPricing` 判断（`catalog_power_differs_from_pricing_power`）。
- **授权缺失即触发第 45 条。** 同一县人民政府未取得省级授权而定价，第 20 条三款都不覆盖，模型得出第 45 条“超越定价权限”成立（`unauthorized_city_pricing_triggers_45`）；取得授权后不再触发（`authorized_city_pricing_not_45`）。
- **第 45 条没有财产性后果。** 对越权定价的机关，本条只设责令改正、可以通报批评和对责任人员的处分，模型把罚款、没收、吊销记为不可用，不补条文没写的后果。
- **第 44 条的两段结构。** 经营者拒绝提供监督检查所需资料，改正期限尚未届满时即可责令改正并警告，但尚不能罚款；期限内改正的不罚；逾期不改正的才“可以”罚款。本法未规定数额，模型不填写金额（`art44StatutoryFineRange` 为 `none`）。

**待法学复核（不预设为立法瑕疵）**：

1. 第 20 条三款未列省级人民政府本身为定价主体，第 3 款却由省级人民政府授权市、县。省级人民政府能否直接制定政府价格，或只能经其价格主管部门制定，模型记为未定（`unlisted_government_actor_left_open`）。可能的分类为 `interpretiveGap` 或 `constructiveLeave`，需结合机构职能规定判断。
2. 第 20 条第 3 款的授权对象是市、县人民政府，未提其价格主管部门；实践中多由市、县价格主管部门具体制定。部门据此定价是否属于第 45 条的“超越定价权限”，模型同样记为未定。
3. 第 44 条罚款的具体幅度是否由配套行政法规或部门规章规定，本专题未核，留待复核时补充依据。

**建模边界**：第 21 条定价依据（社会平均成本、市场供求等）属于实体衡量标准，未建模；第 22 条第 2 款有关单位的如实提供义务、第 46 条价格工作人员责任、第 47 条第 1 款行政收费另行规定，均不在本模块范围。

---

## 公开募集证券投资基金运作管理办法 · 投资比例限制与流动性下限

依据[证监会令第 104 号](https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml)（2014 年 8 月 8 日起施行）第 28 条、第 32 条，关联专题赛道 [#2161](https://github.com/lean-cn-law/lean-cn-law/issues/2161)。上位法《证券投资基金法》2015 年修正本在全国骨架中为 `cn_03_018`。[模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/InvestmentLimits.lean)位于 `CnLaw.Semantics.SecuritiesFunds.InvestmentLimits`。金额、市值按人民币分计，持有数量用同一最小单位，比例一律交叉相乘比较，不使用浮点或四舍五入；零分母或持仓超总量、总资产小于净资产等非法输入一律在校验入口返回无结果（`none`）。

| 条款 | 核对问题与边界 | 公开定理 |
| --- | --- | --- |
| 第 32 条第 1 款第（一）项 | 一只基金持有一家公司发行的证券，其市值超过基金资产净值的百分之十。“超过”不含本数：净值 10000 分、市值 1000 分不构成，1001 分构成；净值为零时返回无结果。 | `overTenPctOfNav_none_iff`、`overTenPctOfNav_iff`、`overTenPctOfNav_false_iff`、`equal_ten_pct_nav_ok`、`one_unit_over_nav`、`overTenPctOfNav_mono` |
| 第 32 条第 1 款第（二）项 | 同一基金管理人管理的全部基金持有一家公司发行的证券，超过该证券的百分之十。按管理人合并计算，两只各自未超过 10% 的基金合并仍可超过 10%；证券总量为零或合并持仓超过总量时返回无结果。 | `overTenPctOfSecurity_none_iff`、`overTenPctOfSecurity_iff`、`overTenPctOfSecurity_false_iff`、`equal_ten_pct_security_ok`、`one_unit_over_security`、`overTenPctOfSecurity_mono`、`aggregate_can_exceed`、`aggregate_can_exceed_witness` |
| 第 32 条第 2 款、第 4 款 | 完全按照有关指数的构成比例进行证券投资的基金品种，不受第（一）（二）项限制，在合法输入下输出豁免结果（`exemptIndex`）。证监会另行规定的其他特殊基金品种是否不受限制，取决于另行规定的内容，模型输出待复核结果（`reviewSpecial`），不推定豁免。 | `doubleTenStatus_none_iff`、`index_exempt`、`special_review`、`ordinary_exceeds_iff`、`ordinary_within_iff`、`ordinary_decided` |
| 第 32 条第 1 款第（四）（五）项及第 4 款 | 一只基金持有其他基金（不含货币市场基金）市值超过净值百分之十，基金中基金除外；基金中基金持有其他单只基金市值超过净值百分之二十，或者投资于其他基金中基金。两类主体互斥；属于第 4 款特殊基金品种时比例部分输出待复核（不豁免禁止投资其他基金中基金）；净值为零时返回无结果。 | `item4Status_none_iff`、`item5Status_none_iff`、`item4_item5_disjoint_scope`、`item4_special_review`、`item4_exceeds_iff`、`item4_within_iff`、`item4_ten_boundary`、`item5_invests_in_fof`、`item5_special_review`、`item5_exceeds_iff`、`item5_within_iff`、`fof_twenty_boundary` |
| 第 32 条第 1 款第（六）项及第 4 款 | 基金总资产超过基金净资产的百分之一百四十。恰为 140% 不构成超限；属于第 4 款特殊基金品种时输出待复核；净资产为零或总资产小于净资产时返回无结果。 | `leverage_none_iff`、`leverage_special_review`、`leverage_exceeds_iff`、`leverage_within_iff`、`leverage_boundary` |
| 第 28 条 | 开放式基金应当保持不低于基金资产净值百分之五的现金或者到期日在一年以内的政府债券，但中国证监会规定的特殊基金品种除外。“不低于”含本数，恰为 5% 满足；非开放式基金不适用，开放式特殊基金品种豁免；净值为零时返回无结果。 | `liquidity_none_iff`、`liquidity_not_open_end`、`liquidity_special_exempt`、`liquidity_shortfall_iff`、`liquidity_compliant_iff`、`liquidity_boundary`、`limits_jointly_satisfiable` |

第（二）项只写“超过该证券的百分之十”，没有像第（一）项那样写明“市值”。模型以同一口径的数量或市值作为输入，不替条文选择口径；若两种口径得出不同结论，应另行复核。货币市场基金不计入第（四）项的“其他基金”，输入时应先剔除。

本模块只判断某一时点的持仓是否落入条文所列情形，不判断超限的原因，也不计算第 34 条六个月建仓期和第 35 条十个交易日调整期。因证券市场波动等管理人之外的因素造成的超限，是否以及何时构成违规，需结合这两条另行判断。第 32 条第 1 款第（三）（七）（八）项、基金合同约定的比例和关联交易（第 33 条）不在本模块范围内。

该办法属于部门规章，暂未在 `data/semantic_coverage/` 登记覆盖条号，后续如确立部门规章覆盖率登记口径可相应补登。

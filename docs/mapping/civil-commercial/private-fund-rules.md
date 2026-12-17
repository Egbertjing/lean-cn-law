## 私募基金：合格投资者募集、二百人上限、禁止保本保收益与登记备案期限

[募集模型](../../../CnLaw/Semantics/CivilCommercial/PrivateFunds/Fundraising.lean)与[登记备案模型](../../../CnLaw/Semantics/CivilCommercial/PrivateFunds/RegistrationFiling.lean)以[《私募投资基金监督管理条例》](https://flk.npc.gov.cn/detail?id=ff80818188c8b06b01898afbf07b6a96)（国务院令第 762 号，2023 年 9 月 1 日施行，见[条例语料](../../../corpus/private_fund_regulation.md)）的仓库语料骨架为依据，募集模型并以版本化法源引用《证券投资基金法》（2015 年修正，全国目录 cn_03_018）第 87 条第 1 款作为二百人上限的依据。判定型事实一般以 FactStatus 输入（未核定的事实保留未定结果），人数与经过的工作日数、月数以 Nat 输入，第 22 条第 1 款备案情形的募集是否完毕与是否已备案两个状态以 Bool 输入。两个模型的 sources_live 分别检查条例生效日和相关条文的现行有效状态。关联赛道见 [#2112](https://github.com/lean-cn-law/lean-cn-law/issues/2112)。

合格投资者身份、是否为他人代持、是否向不特定对象宣传推介、是否已经登记、是否进行投资活动、是否属于名称使用的除外情形、是否全部清算完毕、12 个月内是否已备案首只或新基金，以及经过的工作日数和月数，均由调用方事先核定后作为输入。累计投资者人数按条例第 18 条第 1 款的“累计”口径输入，穿透核查和合并计算由外部完成。模型不处理合格投资者的具体标准（第 18 条第 3 款），不处理第 19 条适当性匹配，也不计算工作日和日历期间。

| 条文 | 核验规则 | Lean 证明 |
|---|---|---|
| 条例第 18 条第 1 款、基金法第 87 条第 1 款 | 只向合格投资者募集或转让，累计投资者不超过法律规定的人数。对非公开募集基金，人数上限为二百人；上限本身不违规。 | art18_iff、cap_inclusive、cap_exceeded、statutory_cap_boundary |
| 条例第 20 条 | 向合格投资者以外的人募集或转让、向为他人代持的投资者募集或转让、向不特定对象宣传推介、虚假片面夸大宣传推介、以托管人名义宣传推介、承诺本金不受损失或最低收益，出现其中之一即违反第 20 条。承诺保本保收益与投资者是否合格、人数是否超限无关。 | art20_iff、guarantee_violates、guarantee_witness、non_qualified_witness |
| 条例第 18 条、第 20 条合并 | 合规募集须同时满足第 18 条第 1 款且不存在第 20 条所列情形。 | compliant_iff、compliant_witness |
| 条例第 10 条第 4 款 | 未经登记使用“基金”或者“基金管理”字样或者近似名称进行投资活动的，受该款禁止，但法律、行政法规和国家另有规定的除外。已登记、未进行投资活动或适用除外规定的，不因该款被禁止。 | name_use_prohibited_iff、registered_name_allowed、non_investment_name_allowed、name_without_investment_not_prohibited、exception_name_allowed |
| 条例第 22 条第 1 款 | 募集完毕之日起 20 个工作日内办理备案。“内”按含第 20 个工作日理解；第 21 个工作日起为逾期，并区分逾期已备案与逾期未备案；募集尚未完毕时期限尚未起算，募集未完毕却出现已备案或正工作日数时返回无结果以防误判。 | filing_boundary、filing_none_iff、not_started_iff、filed_in_time_iff、within_period_iff、overdue_filed_iff、overdue_unfiled_iff、contradictory_not_completed_filed |
| 条例第 14 条第 1 款第（四）、（五）项 | 登记之日起 12 个月内未备案首只私募基金，或者所管理的私募基金全部清算后自清算完毕之日起 12 个月内未备案新的私募基金的，登记备案机构应注销登记；全部清算或 12 个月内备案状态未定时保留未定。这里的 12 个月是模型中的整数月边界（满 12 个月时仍在期间内），不代表已实现日历期限计算。 | noFirstFundWithinYear_iff、twelve_month_boundary、first_fund_unknown、noNewFundAfterLiquidation_iff、liquidation_twelve_month_boundary、liquidation_requires_all、liquidation_unknown_preserved、new_fund_unknown_after_liquidation |

罚则对应关系：第 44 条针对未依第 10 条登记而使用相关名称进行投资活动的情形；第 48 条针对违反第 17、18、20 条关于合格投资者管理和募集方式等规定的情形；第 50 条针对违反第 22 条第 1 款未对募集完毕的私募基金办理备案的情形。模型只刻画上述规则条件，不计算罚款数额，也不判断个案责任。第 50 条的“未……办理备案”是否包括逾期办理，条文没有直接写明，模型不作这一认定，因此在输出中分开保留逾期已备案与逾期未备案。

**私募基金专题 · [#2112](https://github.com/lean-cn-law/lean-cn-law/issues/2112)**

- 第 18 条第 1 款的“法律规定的人数”，对契约型等非公开募集基金即基金法第 87 条第 1 款的累计不超过二百人；以公司、合伙企业形式设立的，还应结合相关法律规定的人数。模型以参数 cap 表示这一人数（函数本身无默认参数），按基金法口径显式传入 statutoryCap（200）。
- 第 20 条再次规定“不得向合格投资者以外的单位和个人募集或者转让”，与第 18 条第 1 款重叠；模型中 nonQualified 同时进入第 18 条合规判断和第 20 条违反判断，见 non_qualified_witness。
- 第 32 条第（三）项也禁止提供、报送信息时承诺保本保收益，并由第 56 条规定罚则，与第 20 条、第 48 条的适用范围不同。本模型只处理第 20 条。

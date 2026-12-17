## 区分环保税的非直接排放、超标缴税和达标暂免

[《中华人民共和国环境保护税法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193032/content.html)（2025-10-28 第二次修正，`cn_05_049`）。模块及命名空间为 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge`。

| 法条 | 事实、范围与结论 | 定理 |
| --- | --- | --- |
| [第2条](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDischarge.lean#L27) | 法定地域、法定主体和直接向环境排放应税污染物须同时成立。地域以外的直接排放不进入本条。 | `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.taxpayer_iff`, `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.directly_discharged_outside` |
| [第4条](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDischarge.lean#L54) | 向法定场所排放、在合标设施或场所贮存或处置固废任一路径成立即不缴相应税。后一路径的场所待核时不能确认。 | `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.either_route`, `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.unresolved_storage_site` |
| [第5条](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDischarge.lean#L72) | 核定固废贮存或处置不合标触发第二款，证据不明仍待定。 | `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.improper_iff`, `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.unresolved_handling` |
| [第5条](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDischarge.lean#L107) | 处理场所排放相应污染物超标触发第一款，与上游第四条不缴相应税可以并存。 | `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.excess_iff`, `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.different_operators` |
| [第12条](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDischarge.lean#L120) | 第一款第三项的暂免涵盖低于或等于标准的排放，排除同次排放的第五条第一款超标情形。 | `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.relief_iff`, `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.exclusive` |
| [第12条](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDischarge.lean#L133) | 恰好达标进入暂免。缺少比较结论时超标和暂免均留待核实。 | `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.at_limit`, `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.missing_comparison` |
| [第26条](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDischarge.lean#L154) | 在第二条主体范围内另核所造成的损害。纳税人身份确定后因果事实仍可能待查。 | `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.damage_iff`, `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge.causal_link_pending` |

分别核定上游排放和处理场所出水、排放的主体与污染物。第四条第一项的污水集中处理场所与第五条第一款、第十二条第一款第三项的城乡污水集中处理场所分别认定。生活垃圾集中处理场所同样须依法设立。`Ordering` 表示经主管标准判定的低于、等于或高于，国家和地方标准如何适用、监测和汇总均由外部核验。`none` 保留待定。

第四条第二项核设施、场所合标，第五条第二款核贮存或者处置行为。出现事实冲突须另行调查。单条路径未成立不推断其他条款下的应税或免税结果。未计算税额，未处理第十二条其他暂免、损害责任种类或数额。示例均为合成事实。

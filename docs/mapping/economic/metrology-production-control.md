## 计量标准使用、器具生产与产品责任

[《中华人民共和国计量法》](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_5fde74a478f44491a30b1fefcca087d7.html)（`cn_05_005`，[第五次修正自2018-10-26施行](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html)）。所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/计量法` 一致。[2026-11-06修改决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)不涉及本法。检索2026-08-28以后的修改决定，未见本法新修正。

[模块及命名空间](../../../CnLaw/Semantics/Economic/Metrology/ProductionControl.lean) `CnLaw.Semantics.Economic.Metrology.ProductionControl`

| 条款 | 要件与边界 | 证明 |
| --- | --- | --- |
| 8 | 企事业单位按需自建自用标准。各项最高标准在一般规则下须由有关政府计量行政部门主持考核，使用前合格。试点适用未明时，最高标准的考核要求待定。 | `highest_use_iff`, `establishment_and_pilot` |
| 12 | 制造或修理任一成立，设施、人员、检定仪器设备均须与该器具相适应。仅修理也须核设备。 | `capacity_iff`, `repair_needs_equipment` |
| 13 | 制造企事业单位拟生产新产品且本单位未生产过，须在投产前由省级以上政府计量行政部门考核样品计量性能合格。“以上”含省级。低于省级即使通过也不满足。 | `prior_assessment_iff`, `first_and_level` |
| 14 | 非法定单位与违规制造、销售或进口须同时查明。只有进口事实，违反规定与否未核，不能认定触犯本条。 | `prohibited_iff`, `import_rule_unresolved` |
| 15 | 制造、修理单位须检定并保证计量性能合格。合格产品另须出证。有证不能替代检定，缺证不能直接认定器具不合格。产品认定合格却已知性能不合格时，出证判断待核。 | `verification_iff`, `certificate_independent`, `conflicting_quality`, `missing_certificate_alone` |
| 17(1) | 个体工商户制造或修理简易器具命中明文许可。未命中不推出禁止。第2款所涉范围和管理办法另核。 | `simple_work_iff`, `outside_unit` |
| 23 | 制造或销售未经考核合格的新产品，涉及停止制造、销售该种产品和没收违法所得，可并处罚款。销售者无需本人首次生产。 | `stop_iff`, `sale_routes` |
| 24 | 制造、修理或销售不合格器具，涉及没收违法所得，可并处罚款。只修理不合格器具可命中本条而不命中第23条。 | `defective_iff`, `repair_routes` |

逐主体、逐器具、逐次行为核对。单项事实未核或证据冲突时，该项取未定。限定主体的判断遇主体不符或未明时返回未定。某项事由不成立不能推出全面免责。

第8条另核北京、上海、重庆、杭州、广州、深圳企业内部使用最高标准的[改革试点，延长至2027-10-22](https://www.samr.gov.cn/xw/zj/art/2024/art_b601b21f5beb4a7e900e4971d18094dd.html)。适用时免去该项考核。模型接收外部核定的试点适用结果，不推算日期，不将试点扩至事业单位。

主管机关、经营条件、定型鉴定及样机试验另核[实施细则第10、14、15条](https://www.samr.gov.cn/jls/zcfg/jlfg/art/2023/art_41061647ce67439b948f1a7ff833bd97.html)。[计量器具新产品管理办法第3条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_8f47e47edcff49e9a2eb2bab7b74fca9.html)将型式批准与销售目的、目录及监管方式相联系。第13条只核法律明文条件。第23条以行为时为准，无适用考核或适用不明时，考核状态取未定。

同一销售中，未经考核合格与单件不合格可各自成立或同时成立。模型只识别事由，不判并罚、金额或第25、26条使用责任。独立的原文与规则对照及法学复核待开展。

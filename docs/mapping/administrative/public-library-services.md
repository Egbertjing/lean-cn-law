## 公共图书馆设立、捐赠冠名与运行

[《中华人民共和国公共图书馆法》](https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905426.html)（`cn_04_067`）原法自 2018-01-01 施行。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=15)行政法第 67 项列明 2018 年修正。[修正决定](https://www.xinhuanet.com/politics/2018-10/27/c_1123620808.htm)自公布之日 2018-10-26 施行。所引文字与文化和旅游部公布的修正文本及仓库固定镜像一致。

模块 `CnLaw.Semantics.Administrative.PublicLibrary.EstablishmentAndOperations`，命名空间 `CnLaw.Semantics.PublicLibrary.EstablishmentAndOperations`。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 15(1) | 六项累积。即使办馆资金足够，其余要求均满足，运行经费来源稳定性待核时，设立条件仍待核。 | `ready_iff`, `funding_boundary` |
| 16 | 联查第15条。已有章程但缺剩余财产处理方案，不能通过。明列事项查齐仍不穷尽“等事项”。 | `charter_iff`, `missing_plan` |
| 17 | 设立、变更、终止逐项配对。事由成立且相应手续未办才确认该项待办。已办设立登记不能替代变更登记。 | `pending_iff`, `change_after_formation` |
| 20(1–3) | 按捐赠者姓名、名称冠名。专藏和专题活动不另查设立者。馆、馆舍和其他设施须核实由公民、法人和其他组织设立。两类都须遵法、符合国家利益和社会公共利益、遵循公序良俗。 | `naming_iff`, `founder_boundary` |
| 24(1–2) | 各馆按宗旨和服务对象需求广泛、合法收集。即使两者满足，政府设立馆未系统收集地方文献，或未保存和传承地方文化，仍欠专项工作。 | `collection_checks`, `missing_local` |
| 28(1) | 保管不善与随意处置分别判断。已处置且未遵守主管部门规定时，确需处置这一事实未核，违反该条件性要求仍未定。 | `breach_iff`, `disposal_independence` |
| 28(2) | 防火、防盗设施即使齐备，易损文献仍须按国家有关规定和标准专门保护，无须兼属古籍或珍贵文献。 | `special_gap`, `fragile_item` |
| 29(2) | 设施设备场地用于商业经营且与本馆服务无关，才触及本款禁令。已知商业经营但服务关联未核，结论未定。 | `business_iff`, `relation_unverified` |

每次核查同一拟设或已设公共图书馆。证据矛盾未解时输入未定。适配性、登记手续、设立者资格、处置必要性及是否符合相关规定均须外部核定。未命中某款不推断全面禁止、许可或处罚。

第38条公休日应当开放、国家法定节假日应当有开放时间的区别，已有 `PublicServices.Culture` 证明。第33、43、44、50、53条的免费服务、收费、隐私等问题沿用 `PublicLibrary.ReaderRights`。本法全文未明列低价或抵押禁令，不能从第28、29条直接推出，其他适用规范另查。

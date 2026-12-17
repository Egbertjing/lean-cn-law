## 煤矿建设、生产、供煤与矿区施工

[《中华人民共和国煤炭法》](https://www.mee.gov.cn/ywgz/fgbz/fl/200802/t20080202_117973.shtml) · `cn_07_010`。原法自 1996-12-01 施行，[第四次修改决定](https://www.caac.gov.cn/XXGK/XXGK/FLFG/201611/t20161117_40678.html)自 2016-11-07 施行。版本见[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=26)。本专题引文与固定镜像一致。

模块 `CnLaw.Semantics.Ecology.CoalLaw.ProductionTrade` · 命名空间 `CnLaw.Semantics.CoalLaw.ProductionTrade`

| 条款 | 事实与法律效果 | 证明 |
| --- | --- | --- |
| 18(1) | 煤矿建设用地须依法办理。征收时还须依法支付土地补偿费、安置补偿费并做好迁移居民安置。手续已办、土地补偿费未付，征收未核则结论未定。 | `taking_iff`、`taking_uncertain` |
| 20 | 分别查投产前依法取证和所查时点无证生产禁令。事后持证不改变投产前取证事实。 | `later_permit` |
| 21 | 国家保护性开采的范围如何取决于重要价值？有重要价值时两种读法一致。若稀缺但无重要价值，两者分歧。 | `scarce_scope_diverges`、`important_convergence` |
| 32 | 矿务局长、矿长及其他主要负责人须守法遵规、加强管理、执行责任制度并采取有效预防措施。同一身份兼报列名职位与其他类别时待核。 | `manager_duties`、`conflicting_role` |
| 33(1) | 企业持证仍须核职工上岗条件。教育、培训缺一即触发禁令，教育已完成但培训未核则未定。 | `permit_no_substitute`、`training_pending` |
| 43(1)–(2) | 煤矿企业或煤炭经营企业供给用户的煤须符合适用的国家或行业标准，质级、质价均相符。另查掺杂、掺假、以次充好，任一即触及禁令。 | `trader_quality`、`abuse_clear_iff` |
| 44 | 即使前三项均满足，不符合同且因此造成用户损失仍触发赔偿。主体不符或无法确认，或全部符合却称因不符致损，均待核。 | `contract_alone`、`supplier_unconfirmed` |
| 52(1)–(2) | 采区内可能危及安全的作业，事前须取得煤矿企业同意、报煤炭管理部门批准并采取安全措施。矿区内有关单位建公用或其他工程，施工前须与煤矿企业协商并达成协议。两款同时适用时分别核实。 | `agreement_independent`、`agreement_no_approval`、`consent_pending`、`risk_pending` |

### 待法学复核与适用边界

- 第 21 条比较“对国民经济具有重要价值”共同修饰两类煤种与仅修饰特殊煤种。后一读法仅为句法假设。[《特殊和稀缺煤类开发利用管理暂行规定》](https://zfxxgk.ndrc.gov.cn/web/iteminfo.jsp?id=18937)第 3 条在共同定义中纳入重要经济价值，假设情形能否实际出现仍待复核。第 11 条另有限制工程建设的规定，本模型未计算。
- 第 32、33 条核管理和职工上岗要求。负责人考核、特种作业资格和专职矿长配备另见[《煤矿安全生产条例》](https://www.chinamine-safety.gov.cn/zfxxgk/fdzdgknr/zcfg/xzfg/202602/t20260203_594029.shtml)第 21、22 条。
- 缺证或冲突事实保留未定。适用标准和损失因果关系由外部核定。第 43 条第 1 款仅取首句。第 52 条只核作业前是否齐备，不判三项手续彼此次序，不推导全面许可或处罚。保留原有第 52、62 条罚则衔接证明。

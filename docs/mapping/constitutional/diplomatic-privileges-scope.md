## 进入使馆、处理外交邮袋与查验私人行李的界限

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Inviolability`，命名空间 `CnLaw.Semantics.DiplomaticPrivileges.Inviolability`。

[《中华人民共和国外交特权与豁免条例》](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276664.shtml)（`cn_02_011`）于 1986-09-05 通过、公布并施行。2026-12-18 核对外交部所载中文文本，本专题引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/外交特权与豁免条例` 一致。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)列为 1986 年通过，检索未见 2026-08-28 后修改或废止本条例的决定。

| 条款 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| 4.1 | 馆舍保护与馆舍资格始终同值，不受进入者身份、馆长或其授权人员是否同意的影响。中国国家工作人员进入馆舍，馆长或经其授权者事先同意即可满足该要件。两路均否定才认定欠缺同意。人员或馆舍资格未确认，进入判断未定。 | `mission_entry_protection_eq_premises`、`mission_entry_consent_iff`、`mission_entry_missing_authority`、`mission_entry_outside_scope` |
| 6、10.1 | 使馆档案、文件或来往公文各有保护依据。获准进入不解除馆舍或档案的不受侵犯。 | `mission_record_basis_iff`、`mission_consent_preserves_records` |
| 10.2 | 对已确认的外交邮袋，开拆或扣留各自触及禁令。资格未确认时不推断可以开拆。 | `diplomatic_bag_prohibition_iff`、`diplomatic_bag_status_unresolved` |
| 10.3 | 每件均须是外交文件或公务用品，还须加封、有可识别的外部标记。清单完整是核实全部物品的证据要求。已知部分合规而清单不全时，整袋合规未定。 | `diplomatic_bag_compliance_iff`、`diplomatic_bag_incomplete_manifest` |
| 12、21 | 在人身不受侵犯的范围内，逮捕或拘留任一措施均触及禁令。外交代表资格未确认时，人身、寓所及财产判断均未定。 | `diplomatic_restraint_iff`、`diplomatic_unconfirmed_agent` |
| 13.1、13.2 | 对受保护行为分别核实寓所和财产。第14条对该财产另有规定与否由外部核定，只改变财产判断，未查明时财产判断未定。 | `diplomatic_property_only_exception` |
| 18.2 | 中国有关机关须有重大理由推定外交代表私人行李内有第1款免税范围外、禁止运进、禁止运出或检疫管制物品。四路均否定才确认免验。查验时另须本人或其授权者在场。 | `diplomatic_inspection_iff`、`diplomatic_exemption_iff` |
| 18.2 | 仅检疫事由成立而本人和授权者均不在场，免验例外成立，当场仍不能查验。行李适用资格或机关权限未确认，两项均未定。 | `diplomatic_quarantine_presence`、`diplomatic_inspection_scope` |
| 21 | 中国公民或获在华永久居留资格的外国人仅就公务行为受此保护。两种身份同时报真时未定。永久居留外国人的私人行为不在此路径内，不能由此推导强制措施合法。 | `diplomatic_official_limit`、`diplomatic_status_conflict`、`diplomatic_special_private_act` |

按同一行为核实身份及公务性质。事实分为已证实、已否定和未定。邮袋合规与资格分查，私人行李查验例外不授权开拆邮袋。第18条第1款仅用于定位免税范围，具体免税资格和重大理由须另核。第13条只核寓所及财产不受侵犯，未计算积极保护措施。第14、15、20、25条不增加登记，相关管辖及执行问题见[原专题](diplomatic-privileges.md)。

个案另查第26条对等待遇及第27条的条约、协议。按第27条，条约另有规定时适用条约，但排除中国声明保留的条款，双边协议另有规定时按协议执行。[《维也纳外交关系公约》](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/gknrlb/tywj/tyqk/200404/t20040408_7949263.shtml)第22、24、27、29、30、36、38条可供对读。例如第22条写馆长许可，条例第4条明列其授权人员，具体授权能否归于馆长须核实。[外交部条约数据库](https://treaty.mfa.gov.cn/Treaty/web/detail1.jsp?objid=1531876003781)列中国保留第14、16条。本模型不裁定个案条约适用，不主张立法缺陷。逐条原文与规则的机器对照缺少唯一已审核快照，法律解释待复核。

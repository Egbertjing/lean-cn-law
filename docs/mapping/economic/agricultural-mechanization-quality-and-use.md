## 农机选购、推广、作业与质量责任

[《中华人民共和国农业机械化促进法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9871703936d2418bb4a931fd52d463b6.html)（`cn_05_036`）自 2004-11-01 施行，本专题采用 2018-10-26 修正施行文本。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)列明该次修正。所引分句逐字核对市场监管总局全文，与固定镜像 `lexifina/china-law@8cfb75cf/法律/农业机械化促进法` 一致。

模块与命名空间均为 `CnLaw.Semantics.Economic.AgriculturalMechanization.QualityAndUse`。表中仅判断所列条件，事实由外部核定。单项证据不足或冲突记为未定。第4、21条主体身份未匹配时未决，其余各行限定于所述主体。否定一项条件不能推出全面免责。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 4.1 | 农民或农业生产经营组织受到强迫，且要求购买的产品由强迫者指定。仅推荐不满足强迫要件。 | `coercion_iff`, `outside_buyer` |
| 14.1 | 销售者就质量不合格所致损失已经赔偿，且该项属于生产者责任，才满足追偿条件。使用者提出先赔请求不能代替付款。 | `recourse_iff`, `before_payment` |
| 15.1–2 | 强制认证目录内，出厂、销售、进口均查认证和标志，缺一即触及第1款。目录外销售仍查强制技术要求。 | `certification_iff`, `missing_mark`, `sale_iff`, `unlisted_sale` |
| 16.2 | 试验鉴定机构已检测的产品兼具适用性、安全性和可靠性，满足公布检测结果的产品条件。未满足不等于禁止公布。 | `publication_iff` |
| 18.2 | 国家和省级支持推广目录均查生产者自愿申请及四项鉴定。即使与第16条共有的三项都通过，先进性未核仍待定。 | `catalogue_iff`, `advanced_matters`, `involuntary_application` |
| 20.2 | 使用者作业须遵守规程。逐个危险部位连同现场核查，两处各有装置或警示即可满足防护条件。部位有装置、现场无装置时，现场标志决定防护结果。 | `operation_iff`, `site_sign_decisive` |
| 21.1 | 有偿作业的提供方为农民或农业机械作业组织，接受方为本地或外地农民或农业生产经营组织。双方自愿仍须平等协商。作业质量标准另核。 | `service_iff`, `unmatched_service` |
| 32.1 | 鉴定机构不按规定为生产者或销售者鉴定、伪造结果或出具虚假证明，还须造成使用者损失。三项行为全否却确认由其致损时未决。 | `appraisal_iff`, `inconsistent_cause`, `false_proof_alone` |

第15条按[《强制性产品认证管理规定》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_1fb2082e0cca45cbb8e70b4a33e15e99.html)第2条理解认证与标志的关系。模型只查本法禁止条件，第41、42条所涉特殊情形及个案免办另核。第16、18条分别取证，比较时仅假设共有指标结果相同。满足第18条第2款不保证实际入选，也不直接确认购机补贴。

第27条的直接发放与贴息、第28条燃油补贴和第34条资金责任见[既有补贴模型](../../../CnLaw/Semantics/Economic/AgriculturalMechanization/Subsidies.lean)。第32条未列鉴定收费标准，本专题不推定收费或免费。第20条只查使用者防护，不判断行政监管履职。上述读法待法学复核，未认定立法缺陷。

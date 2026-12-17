## 包装设计、废物回收与再销售标识

[《中华人民共和国循环经济促进法》](https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673624.shtml)（`cn_07_015`）自2009-01-01施行，[修正决定](https://www.guide.gov.cn/zwgk/fdzdgknr/flfg/gjfg/content_595519)自2018-10-26施行。2026-12-17核对，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/循环经济促进法` 一致。模块及命名空间为 `CnLaw.Semantics.Ecology.CircularProducts.Marketing`。

[生态环境法典](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_e81fe47c6817477da98d33f96fdd11a3.html)第1242条自2026-08-15施行，所列废止法律不含本法。第1227条对本节未规定行政处罚的绿色低碳义务违法行为援引本法等规定，第1224条另管生产经营者违反限制过度包装强制性标准的处罚。本专题只核包装设计，不据此推出该处罚。[2026-08-28现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列2018年修正本，[2026-11-06修改决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)未涉及本法。此后检索未见更新版本。

| 条款项 | 判断与边界 | 证明 |
| --- | --- | --- |
| 19.3 | 设计产品包装物时即须执行包装标准。另查过度包装是否造成资源浪费或环境污染，发生损害并非查明未执行标准的前提。 | `standard_independent`, `packaging_risk` |
| 37.3 | 废物回收交易市场须同时满足环保、安全、消防及其他适用规定。仅明列三类均合格，其余未核时仍待定。 | `market_iff`, `market_open` |
| 38.1 | 废电器电子产品、报废机动车船、废轮胎、废铅酸电池中任一类即满足对象条件。其他特定产品另核。拆解或再利用任一行为触发对有关法律和行政法规的遵守要求。 | `named_suffices`, `other_products` |
| 39.1 | 回收的电器电子产品经修复后销售，须符合再利用产品标准并显著标明再利用。 | `repaired_sale_iff` |
| 39.2 | 需要拆解和再生利用时须交售给具备条件的拆解企业。交售已证实但企业条件未核，履行仍待定。 | `transfer_iff`, `qualification_matters` |
| 40.2 | 销售再制造或翻新产品时，质量须符合国家规定的标准，且在显著位置标明对应类别。 | `resale_iff` |
| 39.1、40.2、56.1.1–56.1.2 | 正确标识存在但位置不显著，销售要求未满足，字面缺标条件也未成立。仅有异类标识时，是否按缺标处理待核。 | `inconspicuous_reuse`, `inconspicuous_resale`, `wrong_label`, `missing_iff` |
| 56.1 | 确认销售者后，列举行为任一成立且违反本法，地方人民政府市场监督管理部门应责令限期改正。主体未确认时只判断行为。 | `correction_iff`, `seller_unverified` |
| 56.1 | 依法吊销营业执照须查实际责令和逾期未改。未责令却报称逾期，吊销条件待定。造成损失的赔偿路径不以逾期为前提。 | `revocation_iff`, `inconsistent_order`, `loss_without_delay` |

每次核同一对象，事实分为已证实、已否定、未核定。产品属性、标准适用、标识位置、违反本法的依据、责令与逾期、损失因果关系均需外部核实。第56条第1款第1项不附加修复条件，第2项按产品类别分别核对。标识位置只在标识存在时评价。按实际类别要求相应标识是本专题的读法，错标的处罚评价留待法学复核。上述反例检验推理边界，未认定法律缺陷。

第15条强制回收、利用与无害化处置沿用 `WasteRecovery.Duties` 的研究范围。第56条罚款区间已有 `FixedFine.CircularEconomy` 证明，本专题不重证、不重复登记。独立原文与规则对照及法学复核待开展。

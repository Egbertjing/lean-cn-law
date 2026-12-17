---

## 进出口商品检验法 · 目录商品免检、监督与复验申请

[《中华人民共和国进出口商品检验法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_c7eb1ede24c3424795bbcf3c7e6bb60a.html)（`cn_05_008`）按[第五次修正决定](https://www.caac.gov.cn/PHONE/XXGK_17/XXGK/FLFG/202106/t20210602_207794.html)自 2021-04-29 施行的文本建模，见[现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_90e35faa8fc8479eb86162a3bcfaca14.html)。本专题法律引句与固定镜像 `lexifina/china-law@8cfb75cf/法律/进出口商品检验法` 一致。模块与命名空间为 `CnLaw.Semantics.Economic.ImportExportInspection.Supervision`。

[实施条例](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1829)采用[2026-08-15 施行的第六次修订文本](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=106851)，[《进出口商品复验办法》](https://www.hengqin.gov.cn/lab/flfg/bmgz/content/post_3644461.html)采用 2018-07-01 施行的修正文本。下表分列法律和配套规范，仅在相应版本适用时联查。主体身份、目录归属、实际免检效力及个案证据均需外部核定。每次检查同一批商品的同一事项。

| 条款 | 场景与边界 | 证明 |
| --- | --- | --- |
| 3、8 | 2021 年修法删除原第22条许可规定。第3条列商检机构和依法设立的其他检验机构。第8条只查后者接受对外贸易关系人或外国检验机构委托的条件，受托方身份不符或不明时未决。 | `subject_iff`、`mandate_iff` |
| 5(1)、5(3)，条例6(2) | 目录商品符合国家条件、收货人或发货人申请并经国家商检部门审查批准，满足法律明列要件。仅生产企业申请时，条例另有明文，仍须批准。两项输出均不替代实际免检认定。 | `exemption_iff`、`producer_only` |
| 5(2) | 列目且未免检时，未经检验不得销售、使用进口商品，未经检验合格不得出口。已检不合格仅触发本款出口禁令。未检却称合格则两项未决。 | `failed_inspection`、`no_inspection`、`contradictory_pass` |
| 19(1)、22 | 商检机构按国家规定抽查本法强制商检范围外商品。国家商检部门和商检机构监督其他检验机构的检验鉴定业务，可抽查其所检商品。后一路径单独核对机关、业务和实际检验。 | `ordinary_iff`、`distinct_spot_bases` |
| 25，条例10 | 许可制度商品须查验单证并核对证货。仅须强制认证的商品也在条例范围内。完成两步仍不能证明证货相符。 | `verification_iff`、`certification_only` |
| 26，条例52 | 检验合格且有需要时可加施商检标志或封识。另查同一对象确由机构加施且遭擅自调换或损毁。标志的加施证据不能配封识的损毁事实。未计算罚款，调换样品或商品另见条例47。 | `choices_iff`、`interference_iff` |
| 27，条例35，复验办法6 | 报检人对商检机构检验结果有异议，自收到结果起15日内申请。因不可抗力或其他正当理由不能申请而中止，原因消除后继续累计。计入0、14、15日合限，16日逾期。总日数或中止日数缺失、中止超过总日数均未决。 | `application_iff`、`time_iff`、`deadline_edges`、`missing_time`、`inconsistent_time` |

[海关免验指南](https://online.customs.gov.cn/static/pages/guides/000729007000/000729007000.html)所载免验办法第2条也列生产企业。明列范围不同不能单独证明规范冲突。第5条禁令未触发也不能据此放行，已检不合格的进口商品另查条例第19、44条。特别检验、其他免检事由和是否必须由商检机构检验须分别核定，参见法律第9条及条例第4至6条。

[海关复验指南](https://online.customs.gov.cn/static/pages/guides/000729006000/000729006000.html)所引复验条文标作第28条，现行法律正文为第27条，第28条规定救济。模型单独返回申请时限判断，非报检人或身份未核时主体与异议的综合判断未决。起算、日历、顺延与中止事实由外部核定。未判申请去向、次数、材料、受理或作出结论的期限。条例和规章的独立证明不登记为法律条文。

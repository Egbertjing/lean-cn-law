## 从耕地管控到应急供粮，谁在何时承担义务？

[《中华人民共和国粮食安全保障法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_a42c9f9bfd5c4cdb9b7a4823a204f015.html)于 2023-12-29 通过，2024-06-01 施行，见[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=22)。仓库编号 `cn_05_065`，所引本法文字与固定镜像一致。模块 `CnLaw.Semantics.Economic.FoodSecurity.Supply`，命名空间 `CnLaw.Semantics.FoodSecurity.Supply`。

| 条款 | 条件与效果 | 证明 |
| --- | --- | --- |
| 13(1–2) | 县级以上地方政府须依据保供目标加强管控、落实优先序、优化结构。村民委员会或农村集体经济组织发现违规后，及时报乡镇政府或县级政府农业农村主管部门，任一路径即可。 | `priority_needed`、`report_omission` |
| 30(1–2) | 企业或其他组织承储任一级政府储备即须分开储备与商业性经营业务。剥离另限企业。仅承储省级储备时，分列读法触发剥离，兼储读法不触发。 | `separation_iff`、`divest_iff`、`provincial_split`、`other_organization` |
| 31(1) | 数量、质量、品种分别核对虚报和瞒报。任一成立即触及禁令。对确定的承储主体，六项全否才排除这两类行为。 | `one_false_report`、`clean_report_iff` |
| 29(3)、30(3)、67(1)(1–2) | 按[《中央储备粮管理条例》](https://xzfg.moj.gov.cn/front/law/detail?LawID=29)（2016-02-06 修订）第 5 条第 2 款核对国务院批准。承储组织动用其中央储备粮，未经批准或未全过程记录，任一即转查行政法规。记录齐全不能替代批准。 | `unauthorized_iff`、`referral_iff`、`outsider_pending` |
| 39、42(2) | 粮食收购、加工、销售任一业务加规模以上条件，再查所在地省级规定的特定情况。单纯储存不满足业务条件。规模不足的加工经营者仍不得掺杂使假、以次充好。 | `stock_scope`、`stock_trigger`、`processing_iff`、`small_processor` |
| 50(1)、51 | 县级以上人民政府按权限确认出现应急状态后应及时启动响应。状态消除后，县级以上人民政府须及时终止实施处置措施并恢复应对能力。启动权限未核仍可核对后段。 | `response_iff`、`late_response`、`recovery_iff`、`separate_stages` |

[国办发〔2020〕44 号意见](https://app.www.gov.cn/govdata/gov/202011/17/464992/article.html)第（四）项另作区域政策核对，检查永久基本农田是否重点用于粮食生产及稻谷、小麦、玉米种植面积是否得到保障（`area_safeguards`）。第 13 条未设单块地种植配额。政策证明不计入全国法律登记。

**待法学复核**　[《云南省地方政府粮食储备管理办法》](https://www.ynjc.gov.cn/jcqzfxxgk/zcwj121/20241128/1570455.html)第 16 条第（二）项自 2025-01-01 施行，要求省级承储企业剥离商业性经营业务，支持第 30 条分列适用的理解。兼储读法用于检验增加这一限制的影响。地方规章不能决定全国解释。

未核定或证据冲突的事实记为未定。主体不符时个案判断未决，业务及规模条件可单查。规模以上按适用标准含本数。当地库存量与及时性需外部核定。模型不推算处罚金额，也不判断谁有权宣布应急状态消除。

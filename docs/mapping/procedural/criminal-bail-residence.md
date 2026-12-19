## 取保候审与监视居住如何衔接？

模块 `CnLaw.Semantics.Procedural.CriminalProcedure.BailResidence`，命名空间 `CnLaw.Semantics.CriminalProcedure.BailResidence`。

[《中华人民共和国刑事诉讼法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)（`cn_09_001`）第三次修正，依[主席令第十号](https://www.spp.gov.cn/spp/zdgz/201810/t20181026_396789.shtml)自2018-10-26施行。所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/刑事诉讼法` 一致。第71条第3款中监视居住与逮捕之间，市场监管总局公布的全文与镜像均用顿号，[公报](https://wb.flk.npc.gov.cn/flfg/PDF/da00605597e54c3099cf628755a26e67.pdf#page=8)网页提取结果显示分号，未据此认定原件有异文。[2026-11-03初审消息](https://v.npc.gov.cn/2026/11/03/VIDEQ5buCSI162etpSgDrXvQ261103.shtml)涉及草案。

| 条款 | 核验范围和边界 | 证明 |
| --- | --- | --- |
| 67(1) | 人民法院、人民检察院、公安机关对犯罪嫌疑人、被告人查四项之一。管制、拘役、独立适用附加刑择一。第2、3项须核不致发生社会危险性，第4项须羁押期满、案未结且需要取保。机关不明、未列入或对象未确认时未定。 | `bail_listed_grounds`、`bail_scope_unresolved` |
| 68 | 已决定取保时，责令提出保证人或交纳保证金恰选一种。并用不合要求，另一种是否责令不明时不能确认单选。 | `bail_single_security` |
| 69 | 保证人须与本案无牵连、有履行能力、享有政治权利、人身自由未受限制，并有固定住处和收入。 | `bail_surety_requirements` |
| 71(1) | 未经批准离市县、变动报告超时、传讯未及时到案、干扰证人作证、毁灭或伪造证据或串供，任一即违规。住址、工作单位或联系方式变动后向执行机关报告。 | `bail_general_breach_iff`、`bail_change_clock` |
| 71(2) | 特定场所、人员会见或通信、特定活动、交存证件分别核对。行为必须与已下达的限制对应。 | `bail_matching_order` |
| 71(3–4) | 违反任一款且已交金，核查部分或全部没收，并列具结悔过、重新交金、提出保证人、监视居住、逮捕供区别情形处理。未交金仍可能因违规且需要逮捕而先行拘留。 | `bail_forfeiture_trigger`、`bail_response_screen`、`bail_detention_without_deposit` |
| 73 | 已交金、取保结束且两款均未违反时，凭解除通知或有关法律文书向银行领取。违规未核清，不能确认领取条件。同一违规记录触发没收审查时，未违规条件不成立。 | `bail_collection_documents`、`bail_forfeiture_blocks_collection` |
| 74(1–2) | 逮捕条件须配合病情、孕哺、唯一扶养、因特殊情况或办案需要更适宜、羁押期满未结且需要监视居住之一。另一路须符合取保条件、不能提出保证人且不交金。仅未提出不能证明无能力提出。 适用范围已确认时，任一路成立即满足条件，两路均否才排除，其余待核。范围未确认时也待核。 | `residence_arrest_route_iff`、`residence_routes_established_iff`、`residence_routes_negated_iff`、`residence_routes_undetermined_iff`、`residence_without_arrest` |
| 75(1) | 原则上在住处执行。无固定住处，或涉嫌危害国家安全犯罪、恐怖活动犯罪之一且在住处执行可能有碍侦查并经上一级公安机关批准，才有指定事由。羁押场所和专门办案场所仍禁用。 | `residence_site_iff`、`residence_forbidden_site` |
| 75(2) | 指定居所实际执行后通知家属。无法通知时适用例外。实际执行未确认时未定。通知义务与是否超时分开核查。 无论经过多少小时或时长是否已知，通知义务均只取决于执行情况和无法通知的例外。 | `residence_notice_duty_eq`、`residence_notice_overdue`、`residence_notice_exception`、`residence_notice_clock` |

按同一人同一阶段核查。第67、74条的病情按严重疾病且生活不能自理整体核定，孕哺限怀孕或正在哺乳自己婴儿的妇女。事实矛盾时输入未定。第71条第2款逐项输入具体命令和对应行为，后续处理和领款使用前两款各自的违规判断。候选为空只表示未确认已交金违规这一前提。模型不选择处分，不推断个案权限或措施整体合法。

第71、75条分别从变动、执行起算。外部核定至报告、通知或尚未完成时至核查的法定计入时长，按覆盖该时长所需的最小整数小时输入。以内含本数，0、23、24小时未超时，25小时超时。未超时不能证明已履行。时长缺失且义务确定时，超时未定。

[关于取保候审若干问题的规定](https://www.court.gov.cn/fabu/xiangqing/372491.html)第4条明确禁止同时使用两种保证。第25、27、29条另涉银行退款通知、没收决定和涉嫌故意新罪时暂扣等程序，未纳入本专题。第79条最长期限与解除见[强制措施期限专题](criminal-procedure-custody-limits.md)。

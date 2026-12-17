## 数据电文的证明与电子认证服务

[《中华人民共和国电子签名法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_4ed0e4a46946479c90a9e0f2c76a11ef.html)（`cn_03_019`）于2019-04-23第二次修正，[本次修改自公布日起施行](https://www.shanghai.gov.cn/cmsres/49/4928419da2214a1f832d7246c1217ddd/8f14e45fceea167a5a36dedd4bea2543.pdf)。[北京市政府所列效力为有效](https://www.beijing.gov.cn/zhengce/zhengcefagui/202202/t20220208_2606143.html)。2026-12-17核对工信部正文，表列9条与固定镜像 `lexifina/china-law@8cfb75cf/法律/电子签名法` 一致。

[既有数据电文模型](data-message.md)处理已核定事实。本次补登记其中12条证明。新增的 `MessageEvidence` 核对第9至12条缺证情形，`Certification` 核对第17、18、23条。模块均在 `CnLaw.Semantics.CivilCommercial.ElectronicSignature` 下，新增证明的命名空间为 `CnLaw.Semantics.ElectronicSignature` 加模块短名。

| 条款 | 哪些事实会改变结果 | 证明 |
| --- | --- | --- |
| 5–6 | 补登记。原件与保存均查有效表现及随时调取。原件另查最终形成以来的完整性，增加背书和法定形式变化本身不影响完整性。保存还查格式相同或转换准确、双方及收发时间可识别。即使满足原件要求，无法识别接收时间仍不能通过保存核验。 | `original_iff`, `preserved_iff`, `original_without_receipt_time` |
| 9 | 无特别约定时，授权、发件人系统自动发送、收件人按发件人认可的方法验证相符，任一即可。约定优先。约定有无或依约结果待核时，不直接改用法定依据。 | `attribution_iff`, `agreed_attribution`, `unresolved_attribution` |
| 10 | 法律、行政法规、约定任一要求即须确认。发件人收到收件人的确认才具备第二句的视为收到依据。义务成立时，确认是否到达仍可未定。 | `required_iff`, `confirmation_iff`, `obligation_without_confirmation` |
| 11 | 收发时间分别依约。默认发送时间看进入发件人控制外的系统。指定系统时看进入该系统的时间，明确未指定才取收件人任一系统首次进入时间。指定情况不明或指定时间早于全体系统首次时间，默认接收时间待核。 | `dispatch_rules`, `arrival_iff`, `designation_bound`, `receipt_agreed`, `receipt_pending_iff`, `receipt_boundary` |
| 12 | 收发各方先查地点约定。无约定时主营业地不明，不能径用经常居住地。确认没有主营业地且经常居住地也无法确定时，地点仍未定。 | `place_order`, `location_pending_iff`, `missing_primary` |
| 17 | 六组条件须同时成立。企业法人资格、专业技术和管理人员、资金和场所、安全达标的技术和设备、密码证明及其他法定条件逐项核实。其他要求未查清时不得径作满足。 | `qualified_iff` |
| 18.1 | 向指定主管部门申请和提交材料均须核查。即使两项完成，实质条件仍可待核。主管部门须在决定前依法审查、征求有关部门意见。自接到申请起计，44、45日符合时间要求，46日超出。日数缺失、倒序或主体不符转复核。许可查发证，不许可查书面通知及告知理由。 | `filing_iff`, `filing_without_verified_conditions`, `decision_iff`, `decision_limits`, `decision_pending`, `refusal_needs_both` |
| 23.1–2 | 拟暂停或终止时，通知有关各方查提前89、90、91日，向主管部门报告查59、60、61日。各组首值不足，末值足够，中间值取决于端点读法。提前量大于60且小于90日时，同日履行只有报告及时。另查与其他提供者协商及妥善安排。 | `joint_difference_iff`, `notice_limits`, `report_limits`, `report_only`, `missing_dates` |
| 23.3–4 | 单列未能达成承接协议的事实。在计划暂停或终止且未吊销时，该事实触发申请主管部门安排承接的义务。协商未决不等于失败。吊销另依主管部门规定处理，本模型不决定该路径。 | `handover_iff`, `revocation_pending` |

同一电文逐事项核实有效约定。三值区分成立、否定与待核。时间和地点另区分已知值、确认不存在、证据不足。指定系统须属于所比的系统集合，日志矛盾只影响默认路径。第10条不推定第11条的时间。第12条沿用[法人经常居住地复核问题](../../../reports/national_300_semantic_audit/review-ledger.md#L134)，不预设法人一定有或没有经常居住地。

第18条“内”按包含本数试算，同日可计0。输入为依法核定的经过日数，起算、工作日、扣除和顺延另核。第23条输入为计划日减履行日，缺日期不判迟延。“日前”分别按至少提前和严格早于倒推日试算。同日履行时，两项均及时的结论只在提前90日发生分歧，单看报告则在60日分歧。未选读法时等值待核。[工信部公布的《电子认证服务管理办法》2015年修订文本](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_79e49c1b615442f9b8ab31c604275d79.html)第10、23至26条供对读，未据此认定端点已有权威解释。未判断许可效力、处罚或立法缺陷。

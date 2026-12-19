## 医师定期考核不合格后，何时可以继续执业？

模块 `CnLaw.Semantics.Administrative.Physicians.AssessmentTraining`，命名空间 `CnLaw.Semantics.Physicians.AssessmentTraining`。

[《中华人民共和国医师法》](https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992842.html)（`cn_04_076`，2021-08-20 通过，2022-03-01 施行）。北京市卫生健康委员会标注有效，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/医师法` 一致。[2026-11-06 修改十五部法律的决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)未涉及本法。检索 2026-08-28 以后的修改决定，未发现本法新修正。

住院医师规范化培训（住培）的结业考核、增加执业范围的考核和定期考核分别核实。例如，暂停期满但复考结果未知时，即使住培结业考核合格，也不能据此确认可以继续执业。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 14(3) | 增加执业范围的一般通道须经相关专业培训并考核合格。法律或行政法规另定资质条件，或是否另有规定待核时，即使两项齐备也暂不判断能否直接援用一般通道。 | `physician_expansion_route`、`physician_special_reserved` |
| 24(1) | 对病历等医学文书及有关资料，隐匿、伪造、篡改均受禁。销毁另核是否擅自。 | `physician_records_prohibition` |
| 24(2) | 即使证明真实，与执业范围无关或类别不符仍触发出具禁令。虚假本身也足够。 | `physician_certificate_prohibition` |
| 38(1) | 国家建立健全住培制度和临床带教激励机制，还须保障培训期间待遇，严格管理培训过程和结业考核。 | `physician_residency_safeguards` |
| 40(1) | 医疗卫生机构须合理调配人力，并按规定和计划保障本机构医师接受继续医学教育。只落实计划不足以证明全部履行。 | `physician_education_guarantee` |
| 42(2) | 县级以上人民政府卫生健康主管部门可直接考核。医疗卫生机构或行业组织须获相应委托。执业经历较长且无不良行为记录才可依本句简化程序，不能据此免考。 | `physician_assessor_authority`、`physician_simplification_conditions` |
| 42(2) | 周期为3年，按36个公历月计算。2年、4年均不符。基准日无效时不输出日期。 | `physician_cycle_exact`、`physician_cycle_neighbors` |
| 42(3) | 受托方须将考核结果报准予注册的卫生健康主管部门备案。只报其他机关不能证明履行。 | `physician_result_recipient` |
| 42(4) | “三个月至六个月”按文义含两端。整月方案下，2、7个月不符，3、4、5、6个月合限。基准日无效也不输出期满日。 | `physician_pause_exact`、`physician_pause_neighbors` |
| 42(4) | 医师定期考核不合格，县级以上人民政府卫生健康主管部门应责令暂停并要求接受相关专业培训。即使暂停期合限，漏掉培训仍不满足两项要求。 | `physician_order_requirements`、`physician_training_not_optional` |
| 42(4) | 因本次不合格实际暂停，期满应复考。提前取得的成绩不能据此确认继续执业。期满当天及以后，复考合格才确认本款许可。日期无效或暂停事实未核时两项待核。 | `physician_retest_sequence`、`physician_retest_invalid`、`physician_retest_timing`、`physician_due_on_anniversary` |
| 49(3) | 阻碍依法执业、干扰正常工作或生活各自受禁。后段另核侮辱、诽谤、威胁、殴打等手段与人格尊严或人身安全受侵害。 | `physician_interference_routes` |

### 适用前提与未决事项

- 每次核同一事项。只判断表中列明的要件。主体资格、委托关系、行为和成绩由外部核定。证据缺失或冲突的事实记为待核。同一身份同时核为直接主管部门和受托类别时，权限与报备履行均待核。受托资格可单独核对，未确认资格时不评价报备履行。第49条其他手段能否纳入“等”也须外部核定。
- 按核定基准日加公历月，无对应日取月末。以对应日为期满比较首日是计算约定。例如 2023-11-30 加3个月至 2024-02-29，前一天复考合格仍不能确认许可。不推定命令起算时刻，不排除非整月方案。培训要求单查，不把培训完成证明另设为复考合格后的许可条件。
- [既有注册与执业模型](physicians-practice.md)已核第15条多机构执业。该条要求办理相关手续，第42条第3款的备案对象是考核结果。复考仍不合格涉及第17条第1款第4项，本专题只判第42条许可不成立，不判注销或处罚。

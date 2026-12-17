## 核验契税发生日、登记查验和登记前退税条件

[《中华人民共和国契税法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193053/content.html)（2020-08-11 通过，2021-09-01 施行，`cn_05_058`）。模块及命名空间为 `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration`。

| 法条 | 事实、范围与结论 | 定理 |
| --- | --- | --- |
| [第9条](../../../CnLaw/Semantics/Economic/Taxation/DeedTaxRegistration.lean#L29) | 合同签订或取得同性质凭证任一路径取当日。两日期冲突时不擅定先后。 | `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.single_basis`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.shared_date`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.conflict_no_priority` |
| [第10条](../../../CnLaw/Semantics/Economic/Taxation/DeedTaxRegistration.lean#L58) | 申报和缴纳均须在登记手续前完成。任一与登记同时均不满足，缺少时序则待查。 | `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.both_before`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.one_at_entry`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.missing_precision` |
| [第11条](../../../CnLaw/Semantics/Economic/Taxation/DeedTaxRegistration.lean#L91) | 查验相应完税凭证、减免税凭证或有关信息满足查验要求。拒办另看是否未按规定缴纳。 | `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.checked_iff`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.refusal_iff` |
| [第11条](../../../CnLaw/Semantics/Economic/Taxation/DeedTaxRegistration.lean#L102) | 查验信息发现少缴时须拒办。已查验减免凭证，合规仍待核时，拒办依据待定。 | `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.information_reveals_shortfall`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.relief_and_unresolved_compliance` |
| [第12条](../../../CnLaw/Semantics/Economic/Taxation/DeedTaxRegistration.lean#L141) | 登记前合同或同性质凭证不生效、无效、被撤销或解除，有已缴税款即可申请。提出该申请才进入依法办理阶段。 | `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.application_iff`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.processing_iff`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.termination_before_filing` |
| [第12条](../../../CnLaw/Semantics/Economic/Taxation/DeedTaxRegistration.lean#L159) | 事由发生在登记之后不走本条路径，先后未明待定。没有已缴税款则无本条可退税款。 | `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.registration_boundary`, `CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration.no_payment` |

限同一纳税人和同一笔普通土地、房屋权属转移。第9条须先核清适用路径，未核清时两项均留空。`none` 表示不能给出日期结论，日期冲突时暂停判断是取证约定。第10条须核定申报和缴纳实际完成的较晚时刻，使用同一时间标尺。仅知同日、先后未明时留空。第11条只核登记机构，查验结果不能单独证明已按规定缴纳，亦不决定登记的其他条件。

第12条的事由与登记先后、已缴税款、提出申请分别取证。税务机关依法办理与最终退付分开。另见[财政部、税务总局公告2021年第23号](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5202092/content.html)第四、五部分。生效法律文书等特殊发生日、无须再登记的特别期限及裁判后权属回转等退税依据均另核。示例为合成输入。

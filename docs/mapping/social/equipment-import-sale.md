## 特种设备安全法进口许可、中文标识及提前告知

[《中华人民共和国特种设备安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html)（2013-06-29通过，2014-01-01施行，`cn_06_022`）。模块与命名空间均为 `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale`。

限第2条及目录范围内且适用本法的特种设备，不涉及第100条的特殊监管情形。第21条按出厂时点核资料和显著标识，第30条第二款转引的随附资料按进口时点核验。设计文件等范围由适用安全技术规范确定，不将中文要求自行扩至一切技术文件。

许可必要性、检验合格、资料完整性和检查验收及销售记录制度是否建立均需外核，待定不作否定。第31条仅核进口前向正确部门作出告知，不设固定天数。第82条第二款限销售单位自行进口，判断责令改正和罚款的事由，不判并罚、具体金额或其他主体。第27条第三款销售禁令及第30条第三款进出口检验规范另核。

| 法条与证明 | 适用事实与结论 | 定理 |
| --- | --- | --- |
| [第21条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L39) | 产品铭牌、警示标志及说明均须设在显著位置。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.display_iff` |
| [第21条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L44) | 出厂文件齐备而未显著设置警示说明，仍有标识缺项。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.incomplete_display` |
| [第27条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L68) | 销售时安全技术规范、相关标准和资料完整性同时核对。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.product_iff` |
| [第27条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L73) | 产品和资料均达标，销售单位是否建立检查验收和销售记录制度仍须独立核查。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.system_separate` |
| [第30条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L89) | 须符合我国安全技术规范、经检验合格，且不需我国生产许可或已取得许可。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.import_conditions_iff` |
| [第30条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L94) | 无证且前两项合格，是否需要许可待核则本款待定。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.missing_license` |
| [第30条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L98) | 未达到检验合格要求时，不论许可状态均无法满足第一款。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.inspection_independent` |
| [第30条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L119) | 随附资料符合第21条且明列四类内容采用中文，才满足第二款。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.files_iff` |
| [第30条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L125) | 进口第一款满足但警示说明缺中文，第二款仍不满足。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.warning_translation` |
| [第31条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L140) | 告知须同时满足进口前和进口地法定接收部门两项条件。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.notice_iff` |
| [第31条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L144) | 告知迟延和提前告知错误对象分别构成缺项。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.notice_defects` |
| [第82条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L163) | 自行进口的销售单位未建立规定制度或未履行提前告知，任一成立即触发第二款。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.correction_iff` |
| [第82条](../../../CnLaw/Semantics/Social/SpecialEquipment/ImportAndSale.lean#L170) | 履行一项不能弥补另一项。制度齐备、已提前告知但接收机关待核时，处罚事由待定。 | `CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale.grounds_separate` |

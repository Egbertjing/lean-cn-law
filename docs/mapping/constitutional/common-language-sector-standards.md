---

## 国家通用语言文字法 · 不同场合的用语用字要求

同样需要使用外语，中文出版物要核对注释，电台播音要核对批准。公共服务招牌还要看两种文字是否同时使用、规范汉字是否居主位。

[《中华人民共和国国家通用语言文字法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=104475)（`cn_02_036`）于 2025-12-27 修订，2026-01-01 施行。2026-12-17 核对商务部和[市场监管总局全文](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9609977550394ce59646b2aa74759083.html)，本专题引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/国家通用语言文字法` 一致。[2026-08-28 现行法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列此版，此后未检出本法修废决定。[2026-11-06 修改十五部法律的决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)不涉及本法。

模块 `CnLaw.Semantics.Constitutional.CommonLanguage.SectorStandards`，定理前缀 `CnLaw.Semantics.CommonLanguage.SectorStandards`。

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 10 | 国家机关执行公务且确认无法律另有规定时适用一般规则。有特别规定则转查该法，主体或公务性质未成立、例外未核时，个案适用待定。 | `official_default`, `official_defer` |
| 11(1–2) | 学校和其他教育机构以国家通用语言文字为基本教育教学用语用字。另核该机构所用教材的规范和标准要求，无教材也可有教学活动。仅取第2款首句。 | `teaching_scope`, `textbook_scope` |
| 12(1–2) | 中文出版物均须符合规范和标准。需要使用外国语言文字时才触发必要的国家通用语言文字注释要求。需要未核不影响一般要求。 | `annotation_trigger`, `publication_independent` |
| 13(1–2) | 广播电台、电视台以普通话为基本播音用语。需要外语播音时须经国务院广播电视主管部门批准。只有确认未获该批准，才能在审批要求成立时认定缺批。 | `approval_required`, `approval_missing` |
| 14(1) | 仅核第2句。因公共服务需要在招牌、广告、告示、标志牌等同时用外国文字和中文，须使用规范汉字并以之为主。使用但未居主位不满足双重要求。称未使用却又称居主位，或并用条件未成立，均不判合规。 | `prominence_trigger`, `concurrent_text`, `prominence_matters`, `display_defer` |
| 17 | 信息处理和信息技术产品单独适用。门户网站、移动应用程序等互联网信息平台须由政府主办或提供社会公共服务。核查其中实际使用的国家通用语言文字是否应符合国家规范和标准。 | `digital_trigger`, `product_independent`, `app_service` |
| 21(1–2) | 岗位以普通话为工作语言，要求工作人员具备说普通话的能力。播音员、节目主持人、影视话剧演员、教师、国家机关工作人员另有等级要求，尚未达标才触发区分情况培训。 | `training_scope`, `teacher_grade_unknown`, `ability_without_listed_role` |

每次核同一对象和用途。表中列举以外的同类标示、平台须另核归类。仅作为移动应用程序考察时，非政府主办且提供社会公共服务也可满足平台条件，服务性质不明则待定。第17条不直接推出每个平台都必须使用国家通用语言文字。

事实缺证或证据冲突按未定输入。条件不成立只否定该项触发条件，不推定免责。注释是否充分、主次认定标准、教材选用、具体岗位等级及第21条第3款行业标准另核。[既有专题](common-language.md)处理第15、16、18、19、29、30、31条，包括影视通用要求、方言和特殊字形许可、法律责任。本专题未将这些许可并入个案判断，不作整体合法性评价。

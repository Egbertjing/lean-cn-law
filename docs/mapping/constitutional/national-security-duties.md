## 国家安全决定权限、审查职责与公民权利限制

[《中华人民共和国国家安全法》](https://www.szns.gov.cn/xxgk/bmxxgk/qsfj/xxgk/zcfg/zcfgjgfxwj/content/post_10698811.html) · cn_02_040 · 2015-07-01 施行 · [效力记录](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201507/t20150727_781243.html)。所引文字与固定镜像一致。

模块 `CnLaw.Semantics.Constitutional.NationalSecurity.Duties` · 命名空间 `CnLaw.Semantics.NationalSecurity.Duties`

| 条款 | 要件与边界 | 定理 |
| --- | --- | --- |
| 35.1–2 | 全国人大核战争与和平议题。常委会决定战争状态的宣布，另须全国人大闭会且遭受武装侵犯或必须履行共同防止侵略条约。 | `war_roles` |
| 35.2, 37 | 全国或个别省、自治区、直辖市整体由常委会决定进入紧急状态。省级行政区内部分地区由国务院依法决定。地域未明时不选机关。 | `territorial_split`, `unknown_area` |
| 64 | 特别重大事件须危及国家安全。另核对应需要、机关分工、其余权限及程序。局部动员仍查常委会，不能套用部分地区紧急状态的分工。 | `regional_area_decision`, `no_area_no_routing`, `mobilization_needs`, `outside_deciders` |
| 36 | 主席宣布紧急状态、战争状态或发布动员令，查全国人大或其常委会相应的合法先行决定。仅有国务院决定不满足本条依据。 | `matching_basis`, `council_alone` |
| 38 | 中央军委统一指挥这一分句同时查军事行动属性与维护国家安全目的。不能据此确认第64条决定权。 | `command_not_decision` |
| 40.1–2 | 地方人大与县级以上地方人大常委会在本行政区域内保证遵守和执行。县级门槛仅限常委会，包含县级。地方政府管理另查辖区与法律法规依据。 | `county_qualifier`, `separate_management` |
| 59 | 外商投资、特定物项、关键技术、网络信息技术产品或服务、涉及国家安全事项的建设项目及其他重大事项或活动，均须核实际或可能影响。兜底项的重大性另核。 | `review_iff`, `residual_risk` |
| 60 | 先查审查范围及中央国家机关部门身份，再分别查法律、行政法规上的决定权和意见权。仅意见权已证实时，决定权仍按自身证据判断。 | `decision_iff`, `opinion_only` |
| 83 | 国家安全工作中需要采取限制公民权利和自由的特别措施时，须依法进行且不超实际需要。适用待核时仍单列两项要求的合并结果。 | `restrictions_iff`, `need_limit` |

联读[2018 年修正的宪法](https://www.cac.gov.cn/2018-03/22/c_1122572643.htm)第 67 条第 19–21 项、第 80 条和第 89 条第 16 项。每次核对同一事项、地域与阶段。证据不明或冲突时由录入者标为未定。主体不合时相应判断未决，条件否定只针对所查要件。

具体程序、先行决定内容、各领域审查权限和实际需要限度均须外部核定。未判定第 60 条监督执行职责的具体分配，不由第 83 条推导授权，也不重复第 80–81 条保护与给付证明。抽取规则的独立对照与法学复核待开展。

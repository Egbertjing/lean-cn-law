## 刑事二审中，谁能启动程序，法院应当怎样审查？

模块 `CnLaw.Semantics.Procedural.CriminalProcedure.AppealProcedure`，命名空间 `CnLaw.Semantics.CriminalProcedure.AppealProcedure`。

[《中华人民共和国刑事诉讼法》](https://wb.flk.npc.gov.cn/flfg/PDF/da00605597e54c3099cf628755a26e67.pdf)（全国目录 `cn_09_001`）采用2018年第三次修正文本，依[主席令第十号](https://www.spp.gov.cn/spp/zdgz/201810/t20181026_396789.shtml)自2018-10-26施行。第227条跨页处另核[中国海警局全文](https://www.ccg.gov.cn/zcfg/202405/t20240515_179.html)。所引法律文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/刑事诉讼法` 一致。2026-12-18 检索时查到[2026-11-03 初审的修正草案](https://v.npc.gov.cn/2026/11/03/VIDEQ5buCSI162etpSgDrXvQ261103.shtml)，未见2026-08-28以后已生效的新修正。

| 条款 | 核验条件与边界 | 证明 |
| --- | --- | --- |
| 227(1),(3) | 不服地方各级法院一审判决或裁定，向上一级法院书面或口头上诉。被告人、自诉人及其法定代理人不另查同意。辩护人、近亲属须经被告人同意。主体或形式不明则未定。被告人有上诉权且确遭剥夺才认定违反禁令。任一条件被否定即排除违反，其余待核。 | `appeal_principal_forms`、`appeal_delegated_consent`、`appeal_missing_identity`、`appeal_deprivation_status` |
| 227(2) | 附带民事当事人及其法定代理人据此只能就附带民事部分上诉。其他身份另查。 | `appeal_civil_scope` |
| 228 | 地方检察院认为本级法院一审判决、裁定确有错误，须向上一级法院抗诉。主体不符时未定。 | `appeal_protest_trigger` |
| 230 | 上诉与抗诉均自接到文书次日起计。判决计10日，裁定计5日，各查末日前后1日及当日。收件日不计数，不判断当天提交无效。 | `appeal_next_day`、`appeal_day_windows`、`appeal_adjacent_days` |
| 233(1)–(2) | 包括单人案件在内，事实和法律适用都审查完整才算全面，不受上诉或抗诉范围限制。另查特别义务，只有共同犯罪中仅部分被告人上诉，且未审查全案或未一并处理，才认定违反。两项判断各自保留待核结果。 | `appeal_full_review_status`、`appeal_joint_breach_status`、`appeal_joint_review` |
| 234(1.1–1.4) | 上诉案件中，列名主体对一审事实或证据的异议须可能影响定罪量刑。死刑上诉、检察院抗诉、其他应开庭案件各自触发合议庭开庭事由。其他依据不明且前三项均不成立时未定。 | `appeal_panel_grounds`、`appeal_unresolved_hearing` |
| 237(1)–(2) | 辩方上诉，按被告人核定抗诉或自诉人上诉是否针对本人。两者均无时二审不得加刑。发回后须有新的犯罪事实且检察院补充起诉，才能据此解除原审限制。解除限制不授予加刑权。 | `appeal_bars_by_stage`、`appeal_exception_scope` |
| 238(1.1–1.5) | 违反公开审判规定、违反回避制度、审判组织组成违法，任一即须撤销原判发回。剥夺或限制法定诉讼权利、其他程序违法各须可能影响公正审判，风险不得跨项借用。 | `appeal_procedural_remand` |
| 243(1)–(2) | 可能判死刑、附带民事诉讼或第158条任一情形，还须省级高院批准或决定，才可延长2个月。特殊情况还需延长须报最高法院批准，未定追加时长。最高法院受理时自定期限。 | `appeal_extension_grounds`、`appeal_further_approval` |
| 243(1)–(2) | 通常审限和首次延长每段各加2个公历月。法院层级不明、最高法院受理或日期不存在时不给固定末日。核定末日计入，检查前后1日。 | `appeal_calendar_none`、`appeal_calendar_pair`、`appeal_month_order`、`appeal_term_neighbors` |

[最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释](https://www.hefeiss.jcy.gov.cn/jcyw1/xsjc/202102/t20210204_3124003.shtml)（法释〔2021〕1号，第655条，2021-03-01施行）用作辅助依据。第394条规定的发回情形可能允许不开庭，表中只查法定开庭事由。具体许可与不开庭后的义务见[二审开庭专题](criminal-appeal-hearing.md)。第402、403条用于区分抗诉对象和重审例外。解释的法源编号待核。

**月末怎样计期？** 解释第202条第1款同时提到下月同日和起算日在月末的情形。以2024-02-29为基准加2个月，对应日优先得到2024-04-29，月末优先得到2024-04-30。两种算法都在目标月无同日时取月末。模型并列返回候选日期，未选定优先顺序。请复核该款对审限的适用，不能直接套用第2款的刑期算法或据此认定立法缺陷。

第105条的交邮、路途、节假日以及第235条的阅卷时间另核。模型只计算未调整的期间，并对外部核定的末日另作比较。第158条的案件分类沿用[强制措施期限专题](criminal-procedure-custody-limits.md)的核验范围，仅输入是否命中。资格、事实和裁量未核定时保留未定，其他已确认条件仍可独立决定结果。

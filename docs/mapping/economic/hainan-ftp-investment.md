## 海南自由贸易港的投资准入、税收优惠与境外固废禁令

模块 `CnLaw.Semantics.Economic.HainanFreeTradePort.Investment`，命名空间 `CnLaw.Semantics.HainanFreeTradePort.Investment`。

[《中华人民共和国海南自由贸易港法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5249174/content.html)（cn_05_062，2021-06-10公布施行）。所引本法分句与固定镜像 `lexifina/china-law@8cfb75cf/法律/海南自由贸易港法` 一致。2026-08-28后未检出本法修废决定，[2026-11-06修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)未涉及本法。

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 18(2) | 国家安全、社会稳定、生态保护红线、重大公共利益及其他国家实行准入管理的领域须全部排除。红线例外成立即不能援用全面放开，仍须另查具体限制。 | `hainan_opening_iff`、`hainan_redline_blocks` |
| 19(1) | 准入前国民待遇与负面清单管理并用。发布港内专用外资准入负面清单，须国务院有关部门会同海南省制定，并在发布前报国务院批准。 | `hainan_foreign_regime_iff`、`hainan_publication_iff` |
| 20(1)–(2) | 放宽市场准入特别清单由国务院有关部门会同海南省制定，承诺即入具体办法由海南省会同国务院有关部门制定。前一清单的制定组合成立，仍不能证明外资清单发布程序合规。 | `hainan_joint_instruments`、`hainan_distinct_lists` |
| 20(2) | [海南省政府令第310号](https://www.hnftp.gov.cn/zczdtx/tzzc/202303/t20230301_3369298.html)第2、7、8条（第15条规定自公布日2022-11-30施行）。适用事项有合格书面承诺、已交部分合规且无不可后补的缺件，触发当场备案出证义务。范围未确认或不适用时不判该义务。 | `hainan_filing_iff`、`hainan_filing_scope` |
| 27(2) | 核对全岛封关运作时的销售税安排。货物或服务均须落在零售环节。未核定实际开征日期、简并税费范围或应纳税额。 | `hainan_sales_stage_iff` |
| 30(1) | 企业查港内注册及企业条件，个人查港内范围及个人条件。两项优惠分别判断。 | `hainan_income_separation` |
| 30(1) | [财税〔2020〕31号](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5202204/content.html)第一条（2020-01-01起，[财税〔2025〕3号](https://jdxq.haikou.gov.cn/xinwen/2025/show-9733.html)第一项延至2027-12-31）。限港内总机构的港内机构所得。适用15%企业税率须港内注册、实质性运营、目录项目为主营且主营收入占比达到60%。等于即满足，少1分不满足，多1分满足。占比达标、注册和目录主营已确认时，实质性运营未核则待核。 | `hainan_company_rate_iff`、`hainan_company_rate_status`、`hainan_company_unverified`、`hainan_sixty_percent` |
| 30(1) | [财税〔2025〕4号](https://jdxq.haikou.gov.cn/xinwen/2025/show-9561.html)第一、四、五项（2025-01-01至2027-12-31）。港内工作且清单核定为高端或紧缺人才，仅实际税负超过15%的部分可免。等于或少1分没有超额，多1分才有。港内工作已核且税负超过15%时，一类资格被否定、另一类未核则待核。 | `hainan_excess_iff`、`hainan_excess_status`、`hainan_excess_unverified`、`hainan_fifteen_percent` |
| 34(1) | 境外来源与固体废物属性同时成立即禁止输入。即便投资适用一般开放规则，也不能据此放行该物品。 | `hainan_waste_ban_iff`、`hainan_opening_with_ban` |

承诺即入逐步实施，第21条的设立便利不能推出普遍凭承诺登记。第32、33条的清单与规划作为背景，个案管控依据另核。未核事实保留未定。两项比例均以分为单位交叉相乘，临界比较适用于阈值恰为整数分且其余条件成立的情形。金额缺失、分母为零或主营超过总收入时待核。所得归属、人才认定、实际税负口径和年度汇算另核。通知的比例不属于第30条明文，未计算税款。

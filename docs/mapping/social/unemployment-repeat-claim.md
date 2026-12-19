## 连续再就业后，怎样核对失业保险金未领月数

[《中华人民共和国社会保险法》](https://jiangsu.chinatax.gov.cn/art/2018/12/29/art_23636_1723.html)第46条（2018-12-29 修正，`cn_06_020`）、[《失业保险条例》](https://xzfg.moj.gov.cn/front/law/detail?LawID=517)第17条（国务院令第258号，1999-01-22 施行）、[《失业保险金申领发放办法》](https://rsj.liaoyuan.gov.cn/xxgk/zcwj/202605/t20260521_737509.html)第15条第（二）项（2024-06-14 第三次修订）。

模块 `CnLaw.Semantics.Social.UnemploymentInsurance.RepeatClaim` · 命名空间 `CnLaw.Semantics.UnemploymentRepeatClaim`

仅核对前次已领取、本轮非自愿中断就业、已登记并有求职要求的普通待遇记录。沿用社会保险法的合并口径，条例和办法规定可以合并。地方新增核定月数须另有依据，国家上限不能代替核定结果。

| 核对环节 | 判断方法 | 定理 |
| --- | --- | --- |
| 重新计算缴费 | 本轮缴费满一年，先按新缴费核对新增月数，再合并前次余额。新缴59个月时申报新增13个月须复核，误加已使用的12个月会放行。 | `combined_record_iff`, `reused_credit_iff` |
| 再度就业 | 已领与未领之和应等于上轮封顶后的核定总数。已领超过该数须复核。 | `next_balance_iff`、`overpayment_invalid_iff` |
| 短期续领 | 领金期间再就业不满一年又失业，本轮缴费也不足一年且无新增核定时，仅正余额可续领。 | `short_resume_iff` |
| 误用封顶前合计 | 多算月数取上轮超限数与本轮距上限的差额中较小者。本轮已达上限时，单看合计无法识别错误。 | `excess_visible_iff`、`carried_excess_exact` |

例如旧余14个月，新增12个月，合并后最多24个月。已领5个月后余19个月，若误记21个月，再新增4个月时合计会从23变成24，再新增5个月时两份账都显示24。例子只检验算法，认定重复入账需要核对实际记录。

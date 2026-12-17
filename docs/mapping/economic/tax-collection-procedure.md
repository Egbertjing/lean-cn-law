## 核定税额后，何时可保全、执行或追征？

[《中华人民共和国税收征收管理法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_1dbea81872cb4fda9ab3ccc45c627531.html)，2015-04-24 [修正施行](https://slhp.ezhou.gov.cn/zwgk/zc/qt/202110/t20211022_434577.html)。截至2026-12-17，检索到2026-11-06 [修订草案公开征求意见](https://www.chinatax.gov.cn/chinatax/n810219/n810780/c5253346/content.html)，未查到新法公布。对照固定镜像 `lexifina/china-law@8cfb75cf/法律/税收征收管理法`，官网第35、38、40条列项前用半角冒号，镜像用全角。引句在冒号前截止，其余所引文字相同。

`cn_05_012` · `CnLaw.Semantics.Economic.TaxCollection.Procedure` · `CnLaw.Semantics.TaxCollection.Procedure`

| 条款 | 本次核验的问题与边界 | 定理 |
| --- | --- | --- |
| 35.1 | 依法可不设帐、应设未设、擅毁或拒供资料、已设但帐证问题致难查、申报逾期经责令后仍逾期、申报依据明显偏低且无正当理由，任一项即可。理由未核不等于无理由。 | `assessment_iff`, `accounting_grounds`, `filing_steps`, `low_without_proof` |
| 38.1, 38.3 | 对生产经营纳税人，有根据认为逃避纳税义务，纳税期前责令限缴，限内发现明显转移或隐匿迹象，责成担保而不能提供，仍须局长批准并排除必需财产。 | `preservation_iff` |
| 38.2, 39 | 已保全且限内缴税触发立即解除义务。未立即解除还须因此造成合法利益直接损失。既称立即解除又确认迟延致损时，赔偿判断未决。 | `compensation_iff`, `conflicting_release` |
| 40.1, 40.3 | 按生产经营纳税人、扣缴义务人、纳税担保人分别核原期限内缴税、解缴、缴担保税款。原期限违约后须经责令再逾期、局长批准且财产不属必需。身份不明或不适格时未决。 | `enforcement_iff`, `unknown_capacity`, `essentials_protected` |
| 51 | 已确认多缴时，税务机关发现即应立即退还。纳税人自结算缴纳之日起3年内发现才满足本句请求的时间条件，考察发现日。 | `refund_boundary` |
| 52.1 | 机关责任导致未缴或少缴时，3年内可要求补缴，禁止加收滞纳金不因届满而解除。 | `no_surcharge`, `missing_deadline` |
| 52.2 | 复用 TaxRecovery 的金额与期限分类。累计达100000元且已过3年、未过5年时，实际延长是否覆盖本次追征才改变结果。此时延长未核则未决。 | `extension_matters`, `invalid_or_unconfirmed`, `extension_days`, `extension_fen` |
| 52.3 | 已定性偷税、抗税、骗税并核实追征标的关联时，前款期限不限制追征。超过5年可与失误路径得出不同结果。 | `beyond_five`, `finding_required` |

**适用范围**　各条独立核验，核定税额不自动授权保全或执行。第35条限纳税人，第4项将难以查帐理解为两类帐证问题的共同条件。第38、40条的批准分别核实，县以上含县级，须为税务局（分局）局长。个人及其所扶养家属维持生活必需的住房和用品均排除。具体财产、等值范围、实施方式及其他程序另核。第39条按[实施细则](https://www.chinatax.gov.cn/chinatax/n810214/c102374/c102377/c102378/c3575330/content.html)第70条核实直接损失。

**时间与证据**　依细则第80至83、109条等另核责任、失误、累计金额、起算及顺延。第52条补缴和追征从应缴未缴或者少缴之日起算。输入法定末日与事件的日序或日序差，不接收年月日编码。期限内含末日，差值 −1、0、1 分别为前日、当日、次日。金额用分。第51条不判细则第78、79条办理期限、利息例外及抵扣。事实未核保留未定，各原因分别输入，混合归责须另核。第88条救济仍见 `PeerTaxAdministration`。这些结论仅限模型所列条件。

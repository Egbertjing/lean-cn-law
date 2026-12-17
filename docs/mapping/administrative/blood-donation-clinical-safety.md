## 从血站采集到临床用血的核查与费用减免

[《中华人民共和国献血法》](https://www.fxxq.gov.cn/xqq/file/2023-11-16/17001036281374028e4928a108a34198018bd612a5691edf.pdf)（cn_04_032）于 1997-12-29 通过并公布，1998-10-01 施行。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=12)列明制定版本。所引分句与固定镜像 `lexifina/china-law@8cfb75cf/法律/献血法` 一致。

[CnLaw.Semantics.Administrative.BloodDonation.ClinicalSafety](../../../CnLaw/Semantics/Administrative/BloodDonation/ClinicalSafety.lean) · `CnLaw.Semantics.BloodDonation.ClinicalSafety`

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 2.2, 9.1 | 自愿献血的健康公民已满 18 至 55 周岁均在提倡范围，17、56 周岁在范围外。血站仍须免费作必要检查。身体不符触发说明和禁采，条件未核则待定。 | `encouraged_iff`, `screening_triggers`, `encouragement_no_clearance` |
| 9.2 | 200 毫升是一般量。199 和 201 偏离一般量，均未超限。399 和 400 未超限，401 超限。实采记录为 0 或缺失时两项待核。 | `volume_limits`, `missing_records` |
| 9.2 | 两次全血采集间隔不少于 6 个公历月，含届满日。以 2023-08-31 起算，2024-02-28 不足，2024-02-29 和 2024-03-01 满足。日期缺失、无效或倒序均待核。 | `interval_result`, `cutoff_inclusive` |
| 10.3, 13 | 血站未检或检测不合格均不得向医疗机构供血。未查到记录与确认未检有别。血站检测合格仍可能发生医疗机构漏核。临床不合国家规定标准即禁用。 | `supply_bar`, `separate_checks` |
| 14.1, 14.2 | 逐项核采集、储存、分离、检验费用，其他项目另核。临床需要用血的无偿献血者本人免交。配偶或直系亲属所请求的免交或减交另须适用的省级规定支持。兼具身份时分别判断。 | `named_relief`, `unresolved_relief` |
| 19, 22 | 血站违规采集与医疗机构医务人员将不合标准的血液用于患者分别触发责令改正。赔偿还须该行为给献血者或患者造成健康损害。主体不符或未定、否认用血却确认该用血致害，均待核。 | `collection_triggers`, `patient_triggers`, `unconfirmed_actor`, `conflicting_use`, `harm_pending` |

全血采集量按整毫升输入。目标月无对应日取月末，不因节假日顺延，这两点是计算约定。模型不判断单采血小板间隔、实际献血资格、地方减免标准或赔偿额。第 11、18、20 条沿用既有专题。不能仅凭采集量结论认定非法采集。

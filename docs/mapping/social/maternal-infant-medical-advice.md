## 从婚前检查到手术同意，医师的意见产生什么义务？

[《中华人民共和国母婴保健法》][law]（cn_06_011）自1995-06-01施行，2017-11-04[第二次修正][decision]，本版自2017-11-05施行。北京市卫健委所载本专题引文与固定镜像一致。

模块 `CnLaw.Semantics.Social.MaternalInfantHealth.MedicalAdvice`

| 条款 | 改变结论的事实与判断边界 | 证明 |
| --- | --- | --- |
| 8 第1、2款 | 严重遗传性疾病、指定传染病、有关精神病三类都查过才确认项目齐全。经婚检后，机构即应出具证明，无须查出疾病。是否已经婚检另行取证。 | `complete_iff`、`outstanding_iff` |
| 9 | 婚检后，指定传染病处于传染期或有关精神病处于发病期，医师应提意见，准备结婚的双方应暂缓结婚。医师尚未提意见也不推迟暂缓义务。 | `defer_iff`、`advice_missing` |
| 16 | 医师发现或怀疑育龄夫妻患严重遗传性疾病即应提意见。夫妻应据此采取相应措施，核对具体依据还要查医师是否已提意见。 | `suspicion_and_basis`、`measures_basis_iff` |
| 17 | 产前检查后，发现或仅怀疑胎儿异常均触发诊断要求。尚未完成诊断时，第18条的前提未齐。 | `diagnosis_iff`、`suspicion_before_diagnosis` |
| 18 第1至3项 | 产前诊断后，胎儿患严重遗传性疾病、有严重缺陷，或因孕妇患严重疾病而继续妊娠可能危及其生命安全或严重危害其健康，任一项足以要求医师向夫妻双方说明并提出终止妊娠医学意见。仅最后一种健康风险待查、其余均否定时，结论未定。 | `advice_iff`、`health_risk_decides` |
| 19 第1款 | 依本法施行终止妊娠或结扎手术，分别查本人同意并签署意见。本人无行为能力时改查监护人。身份分支未明时保留未定。即使第18条义务成立，本人同意但未签署也不满足本人分支。 | `consent_iff`、`capacity_pending`、`advice_without_signature`、`guardian_signature` |

疾病归类按第38条等另核，病期、严重程度、因果联系、行为能力和监护关系均须外部取证。证据不足或冲突的事实记未定。第9条不判断婚姻效力。[民法典第1053条][code]另问重大疾病的婚前告知，不能直接套用婚检分类。

[实施办法][rules]（2023年修订）第4、17、21条涉及知情选择、措施选择和疾病目录。模型不指定措施，也不从诊断要求推出强制实施权。[产前诊断技术管理办法][prenatal]（2019年修订）第24条还涉及发现胎儿异常后的夫妻方案选择、知情同意书和孕妇缺乏认知能力时近亲属代选。该程序与第19条的手术同意分别核对，不能仅凭近亲属身份推定监护资格。模型只判断第19条第1款要件，不裁定两套程序在个案中的衔接、手术许可或免费服务。独立原文对照和法学复核待开展。

[law]: https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992827.html
[decision]: https://www.caac.gov.cn/XXGK/XXGK/FLFG/201712/t20171211_47957.html
[code]: https://nmca.miit.gov.cn/zwgk/zcwj/flfg/art/2021/art_fa4b2d35db784827b280bc785e8df7d5.html
[rules]: https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=97800
[prenatal]: https://www.nhc.gov.cn/wjw/c100221/202201/681c3d285fe149abb8fcf2779f6aef21/files/%E4%BA%A7%E5%89%8D%E8%AF%8A%E6%96%AD%E6%8A%80%E6%9C%AF%E7%AE%A1%E7%90%86%E5%8A%9E%E6%B3%95.pdf

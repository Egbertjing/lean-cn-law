---

## 证券投资基金法 · 基金财产禁止投资与活动、关联交易程序

依据《证券投资基金法》2015 年修正本第 73 条和[《公开募集证券投资基金运作管理办法》](https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml)第 32 条第 1 款、第 33 条，关联专题赛道 [#2161](https://github.com/lean-cn-law/lean-cn-law/issues/2161)。全国骨架 `cn_03_018`。[模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/ProhibitedActs.lean)位于 `CnLaw.Semantics.SecuritiesFunds.ProhibitedActs`。

| 条款 | 核对问题与边界 | 公开定理 |
| --- | --- | --- |
| 基金法第 73 条第 1 款 | 第（一）（三）（五）（六）（七）项直接列为禁止；第（二）项的向他人贷款或提供担保以“违反规定”为条件；第（四）项禁止买卖其他基金份额，但证监会另有规定的除外。 | `unconditional_items`、`lending_prohibited_iff`、`other_funds_exception_iff` |
| 基金法第 73 条第 1 款第（四）项与办法第 32 条第 1 款第（四）项 | 办法允许一只基金在净值百分之十以内持有其他基金（不含货币市场基金），并允许基金中基金持有其他基金。若把办法的允许读作“另有规定”，限额内持有不属于禁止；否则按字面仍属禁止。两种读法分别建模并证成精确分歧域与分歧见证，不预设结论。 | `readings_agree_when_csrc_allows`、`readings_disagree_iff`、`readings_disagree_witness` |
| 办法第 33 条 | 关联交易须事先取得托管人同意并披露；重大关联交易还须提交董事会审议并经三分之二以上独立董事通过。“三分之二以上”含本数：3 名独立董事中 2 名赞成满足，5 名中 3 名不满足；独立董事人数为零或赞成人数超过总人数时，无论是否重大关联交易，一律返回无结果（`none`）以防与未达门槛混淆。 | `relatedPartyProcedureOk_none_iff`、`relatedPartyProcedureOk_none_of_zero_total`、`relatedPartyProcedureOk_none_of_gt`、`relatedPartyProcedureOk_some_true_iff`、`relatedPartyProcedureOk_some_false_iff`、`related_requires_prior_consent`、`related_requires_disclosure`、`major_requires_board`、`nonmajor_iff`、`two_thirds_boundary`、`twoThirdsIndependents_iff`、`twoThirdsIndependents_false_of_gt`、`twoThirdsIndependents_false_of_zero_total`、`twoThirdsIndependents_eq_evaluateVote` |

“重大利害关系”“重大关联交易”的认定标准、持有人利益优先和防范利益冲突的实质判断，不由模型决定。董事会至少每半年审查一次关联交易事项，属于持续性义务，本模块未建模。办法第 54 条把违反第 33 条的处罚指向基金法第 130 条，而第 130 条的文字针对第 73 条第 1 款第（六）项，这一援引关系留待复核。

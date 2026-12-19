# 什么情况可以请求撤销：民法典第147、148、151条的边界

[English](../../en/topics/civil-commercial/civil-voidable-grounds.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/VoidableGrounds.lean) · [映射分片](../../mapping/civil-commercial/civil-voidable-grounds.md)

重大误解、一方欺诈与显失公平是《民法典》总则编规定的三类可撤销事由。它们都在什么条件下成立、需要哪些事实要件、与第三人欺诈和胁迫如何区分？本专题把第147、148、151条拆成可核对的要件，并与既有第三人欺诈、胁迫、撤销权期间模块衔接。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百四十七条、第一百四十八条、第一百五十一条。
- 第三人欺诈（第149条）、胁迫（第150条）、撤销权除斥期间（第152条）分别由既有 `ThirdPartyFraudVoidable`、`DuressRevocableWindow`、`CivilTimeLimits` 处理，本专题不重复。
- 未纳入：重大误解对象与“重大”判断、欺诈故意与因果关系、危困状态/缺乏判断能力/显失公平的个案认定、举证责任、撤销程序、撤销后返还与赔偿（第155条等）。

## 模型核到的边界

- **重大误解（第147条）**：存在误解、误解达到重大程度、民事法律行为基于该重大误解实施，三项同时成立才产生撤销权。
- **一方欺诈（第148条）**：一方实施欺诈手段、使对方在违背真实意思情况下实施民事法律行为、民事法律行为已实施，三项同时成立才产生撤销权。
- **显失公平（第151条）**：一方利用对方处于危困状态或者缺乏判断能力，该利用行为致使民事法律行为成立时显失公平，且民事法律行为已实施；危困状态与缺乏判断能力任一成立即可，但须有因果致使成立时显失公平。“等情形”保留为开放范围。

## 算例与边界

- 存在误解且基于该误解实施，但误解未达到重大程度：重大误解撤销权不成立。
- 一方欺诈并导致对方违背真实意思实施民事法律行为：受欺诈方取得撤销权；仅存在欺诈手段但未导致违背真实意思：不成立本条撤销权。
- 一方利用对方危困状态，致使民事法律行为成立时显失公平并已实施：受损害方取得撤销权；利用行为成立但未致使显失公平或因果关系待核：分别为否定或未定；利用危困状态与缺乏判断能力均不成立：不成立本条撤销权。

## 待法学复核的问题

1. “重大误解”的对象与“重大”的判断标准（行为性质、对方当事人、标的物品种质量规格数量等）；与《总则编解释》相关条文的衔接。
2. 一方欺诈（第148条）与第三人欺诈（第149条）、胁迫（第150条）的边界，以及欺诈故意、因果关系和举证责任的认定。
3. 第151条“危困状态、缺乏判断能力等情形”的开放范围与“成立时显失公平”的判断时点，主客观要件的把握。

## 范围与验证

- 模型证明的是第147、148、151条所写要件在给定事实输入下的逻辑后果；误解、欺诈、危困、因果关系、显失公平及举证事实由外部核定，不代替个案裁判。本模块区分事由成立、撤销权存续与实际撤销：只判断事由/撤销权是否成立，不判断除斥期间经过后权利是否存续或法院、仲裁机构是否实际撤销。
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.VoidableGrounds`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/VoidableGrounds.lean --check-downstream`：全量 8/8 变异全部被拦截（0 存活）。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-voidable-grounds.json`](../../../data/semantic_coverage/civil-voidable-grounds.json)。

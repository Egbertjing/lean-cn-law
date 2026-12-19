## 《民法典》第一百四十七、一百四十八、一百五十一条：重大误解、一方欺诈与显失公平的可撤销事由

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百四十七条、第一百四十八条、第一百五十一条：重大误解、一方欺诈与显失公平的可撤销事由。第三人欺诈（第149条）、胁迫（第150条）、撤销权除斥期间（第152条）另见既有 `ThirdPartyFraudVoidable`、`DuressRevocableWindow`、`CivilTimeLimits` 模块，本专题不重复。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.VoidableGrounds` · 命名空间 `CnLaw.Semantics.CivilCommercial.VoidableGrounds`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百四十七条（重大误解） | 存在误解、误解达到重大程度、民事法律行为基于该重大误解实施，三者同时成立时行为人取得撤销权。 | `art147_mistake_iff`, `art147_mistake_exact`, `art147_mistake_negated_iff`, `art147_mistake_edges` |
| 第一百四十八条（一方欺诈） | 一方实施欺诈手段、使对方在违背真实意思情况下实施民事法律行为、民事法律行为已实施，三者同时成立时受欺诈方取得撤销权。 | `art148_party_fraud_iff`, `art148_party_fraud_exact`, `art148_party_fraud_negated_iff`, `art148_party_fraud_edges` |
| 第一百五十一条（显失公平） | 一方利用对方处于危困状态或者缺乏判断能力、该利用行为致使民事法律行为成立时显失公平、民事法律行为已实施，各项同时成立时受损害方取得撤销权；危困与缺乏判断能力任一成立即可，但均须因果致使成立时显失公平。 | `art151_unfairness_iff`, `art151_unfairness_exact`, `art151_unfairness_negated_iff`, `art151_causation_edges`, `art151_unfairness_edges` |

**未纳入本模块。** 重大误解的对象与“重大”判断、欺诈故意与因果的具体认定、违背真实意思、危困状态/缺乏判断能力/显失公平及第151条因果关系的个案认定、举证责任、撤销权行使程序、除斥期间（第152条）及撤销后的法律后果（第155条等）由外部规范或审理者核定。

**适用说明。** 本模块只表达三类可撤销事由的法定要件与撤销权成立，区分事由成立、权利存续与实际撤销，不判断除斥期间经过后权利是否存续或法院、仲裁机构是否实际撤销，也不评价撤销后的返还、折价补偿或过错责任；第一百五十一条“等情形”保留为开放范围，不自行扩张到未列明情形；第三人欺诈、胁迫与除斥期间均不在本模块范围。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.VoidableGrounds`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/VoidableGrounds.lean --check-downstream`（全量 8/8 变异拦截，0 存活）；公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-voidable-grounds.json`](../../../data/semantic_coverage/civil-voidable-grounds.json)。

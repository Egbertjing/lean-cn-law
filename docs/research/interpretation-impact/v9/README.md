# 物业费提价解释变更复核表 · P1 v9

研究对象为 [PropertyOvercharge.lean](https://github.com/lean-cn-law/lean-cn-law/blob/9b29779c489af25eb7f2b63954aea8f85642162c/CnLaw/Semantics/CivilCommercial/Contracts/PropertyOvercharge.lean)，与 49c63b7b 的该文件内容相同。本实验独立于 #2242。通过[研究入口](../README.md)恢复共享的 Observation 模块。

## 1–3　比较对象、分歧与组合

保留原 rateCandidate 的 strict 和 existingTerm。原模型以物业服务解释第 2 条和民法典第 278 条为背景。两候选均为 unverified，非现行口径认定，见原模块 rate_candidates_unverified。已有条款实施需要独立确认其合法、有效及确属实施，不能从通知或缴费倒推。只在同一争议收费组成部分、同一事实快照、同一提价类型上比较；原模型无独立时钟参数，不推断跨期效力。以下仅复核模型行为。

1. domains、common 证明 A/B 共同域为 rateIncrease，双向差为空，witness 在域内。扩围、重复、普通及类型不明均在比较域外。域内证据不足另列。
2. 唯一候选对 A/B。witness 固定四项违反依据均否、集体决定否、其他要求是、既有条款实施是。local_diff 复用 readings_diverge，A 判违规、B 判不违规。
3. links 全称证明原始三个后果与统一 judge 相等。只替换违规分类节点，救济事实、请求、证据和量化规则不变。具体变化见 concrete。

## 4–5　后果变化和保持

Evidence 取否、未定、是。下列变化均按完整状态，包含与未定之间的变化。设 V 为集体决定，E 为既有条款实施，O 为其他要求，B₀ 为四项违反依据的合并结果。region 证明仅在下列两种情况之一发生分类变化。

- V 否，E 非否，O 非否，B₀ 非是。
- V 未定，E 是，O 是，B₀ 否。

对任意两个分类结果，后果变化当且仅当分类不同且附加条件为是，或分类不同、附加条件未定且至少一个分类为否。附加条件为否总会消解分类差异。见 pass_iff。

| 判断 | 固定条件与例子 | A → B | 全域依据 |
|---|---|---|---|
| 未缴抗辩 | witness 与 unpaidExample | 支持 → 否 | defense，附加条件为未缴请求与提出抗辩；no_demand 证明无未缴请求必不支持 |
| 已缴返还 | 同一提价与 paidExample | 支持 → 否 | refund，附加条件为已收取与请求返还；unpaid 证明未收取时两读法均否 |
| 量化金额 | paidExample，独立输入 100 分 | some 100 → none | amount，恰有一方返还为是且存在确定正整数分时才变化；未收取时两读法均 none |

## 6–8　安全替换、信息丢失和未定

6. A′ 用三值德摩根律直接析取违反依据、集体决定的否定和其他要求的否定。alt_domain、equivalent、preserve 覆盖全部提价事实及任意救济输入。migrate 从 unpaid_only_no_refund 迁移未收取不支持返还；migrate_fen 从 refund_exact_fen 迁移任意正整数分，须有返还依据和独立已收金额。域外不承诺等价。
7. 固定 B 和 unpaidExample，将既有条款实施字段遮蔽。unauthorizedIncrease 与 witness 其余字段相同，B 的抗辩支持却为是与否。loss 实调 Observation.noDecoder，排除仅凭其余字段全域恢复该判断。
8. missing 把集体决定改为未定。A 未定、B 明确否，两者 holds 均不成立。distinctions 区分 some none、some (some false) 与域外 none，不计成双方确定相反。boundaries 用支持但金额缺失、零分、1 分以及依据未定和否定作对照。金额 none 不能还原返还依据。未计算整张账单、利息或真实个案结论。

## 复现与计数口径

在仓库根目录执行 `python -B docs/research/interpretation-impact/replay.py v9`。入口从 Git 读取固定的上游文件，校验摘要并在临时目录运行 [verify.py](verify.py)。[Fee.lean](Fee.lean) 新增 23 条定理，复用 [Observation.lean](../v8/Observation.lean) 的 6 条定理。[验证记录](validation.txt) 对应独立研究包。

[Checks.lean](Checks.lean) 先核对 81 种违反依据组合。再将四项违反依据归并为一个三态值，取 81 种提价证据、81 种救济证据和 4 种金额输入（缺失、0、1、100 分），共 26,244 行。Python 以三值序上的最大值、最小值和补值核对两个原模型的逐行四项输出。编码 0 表示金额 none，正码 k+1 表示 some k。

| 判断 | 变化行数 | 确定相反 | 涉及未定 |
|---|---:|---:|---:|
| 违规收费 | 2,916 | 324 | 2,592 |
| 未缴抗辩 | 540 | 36 | 504 |
| 已缴返还 | 540 | 36 | 504 |

两边均确定且不同才计入确定相反。金额为可选整数分，另有 144 行变化，其中 1 分与 100 分各 72 行变为 none。各项可能重叠。数量来自执行复算，含边界输入，不代表真实案件比例。金额条件的符号证明覆盖任意正整数分，枚举仅取上述四个输入。

## English summary

The same rate increase is evaluated under two unverified readings. The unpaid example changes the defense but leaves the refund unsupported. In the paid example, refund support changes and a quantified amount of 100 fen becomes unavailable. An unavailable amount alone cannot establish whether a refund is supported. These are model comparisons with no claim about current law.

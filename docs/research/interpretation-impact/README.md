# 从最小区分见证到法律后果追踪与安全复用

[提议与第六节验收](https://github.com/lean-cn-law/lean-cn-law/discussions/2534#discussioncomment-20477148) · [协作计划](https://github.com/lean-cn-law/lean-cn-law/issues/2343#issuecomment-7801098609) · [maix00 的设计](https://github.com/lean-cn-law/lean-cn-law/discussions/2534#discussioncomment-20476097) · [声明与证明传递 #2242](https://github.com/lean-cn-law/lean-cn-law/pull/2242)

[受遗赠复核表](v8/README.md) · [物业费提价复核表](v9/README.md) · [研究讨论](https://github.com/lean-cn-law/lean-cn-law/discussions/2534#discussioncomment-20487061)

## 换一种解释，哪些结论需要重验？

先读 [受遗赠八项复核表](v8/README.md) 和 [Review.lean](v8/Review.lean)。沿用原模型，生前已知受遗赠，死亡为第 0 天，第 75 天知悉死亡，第 76 天声明，第 140 天查询，无顺延，截止时刻未知，不愿主动参加。只改变期限起算读法。A 是个案读法在迟知情形的未核实外推，B 是征求意见稿的反事实读法。均不作为现行规则。实验没有判定哪种解释正确。

| 同一组事实下的对照 | 程序结果 | 复用边界 |
|---|---|---|
| 接受，A → B | 排除 → 追加为共同原告 | 原排除结论失效 |
| 改为放弃，A → B | 期限判断变，排除保持 | 不能由下层差异直接推断上层改变 |
| 放弃且改为第 16 天知悉 | 排除 → 待核 | 仍未发出追加指令，不能将待核记为确定的否 |
| A → 独立计算截止日的 A′ | 全实验域输出相同 | 复用上游 march_declaration，见 migrated |

[Impact.delta](v8/Impact.lean) 在约定参数内给出完整程序结果变化的充要条件。知悉日记为 n，查询日为 q。接受时 n ≥ 16，放弃时 n = 16，无声明时 n ≥ q − 60。仅放弃且 n > 16 时期限变化被消解。对固定前提、仅依赖事实与目标输出的旧性质，只需重验输出变化域。跨域、涉及内部实现的定理须另行论证。

[逐行复算](v8/validation.txt) 取 77 个知悉日、两种查询日、三种声明情况、两种意愿。924 行中期限状态变化 522 行，240 行被消解。程序结果变化 282 行，其中保留地位的确定答案相反 272 行，排除转待核 10 行。该计数来自执行，变化条件、互斥、等价、丢失声明期限状态后不能恢复追加指令由 Lean 证明。八项在同一实验域完成，多个输出来自同一程序步骤。尚待独立复审及法学复核。

## 研究记录与归属

[早期研究计划](history.md)和[联合实验设计稿](design.md)保留当时假设，以下表及 v8、v9 复核表为当前口径。各版累计数不可相加。

| 版本 | 问题与证据 |
|---|---|
| [v1](v1/README.md) | 固定二值观察的容量界、严格链界、四组候选逐对复验及日期分段 |
| [v2](v2/README.md) | 观察充分性、最小字段、五张矩阵遮蔽、信息丢失与精化反例 |
| [v3](v3/README.md) | 观察擦除、整日丢失与底层证据缺失的区别 |
| [v4](v4/README.md) | 360 组可达组合和 196 个旧方案的迁移成本 |
| [v5](v5/README.md) · [主线兼容](v5-main/README.md) | 自适应决策树、固定题库和最坏路径 |
| [v6](v6/README.md) | 补证 41 日与 43 日两口径，重试、永久失效、非等成本及加权成本 |
| [v7](v7/README.md) | 在 #2242 的 932fd644 上实验差异传递和单点保持，未验证整个 PR |
| [v8](v8/README.md) | 主线 49c63b7b 独立复现，六个研究模块共审计 76 条显式定理，含新增 24 条 |
| [v9](v9/README.md) | 物业费提价的两项请求、金额边界、等价改写与信息丢失。审计新增 23 条和复用 6 条定理 |

沿用 Shinyeiceblue 在 [#2534 回测](https://github.com/lean-cn-law/lean-cn-law/discussions/2534#discussioncomment-20479719) 和 [#2560](https://github.com/lean-cn-law/lean-cn-law/pull/2560)、[#2576](https://github.com/lean-cn-law/lean-cn-law/pull/2576)、[#2578](https://github.com/lean-cn-law/lean-cn-law/pull/2578) 中的逐对证明、见证及下界分析。我们用通用 Lean 定理复验既有候选的 45 个答案、31 对分歧及最少 2、2、3、3 项固定二值观察。[#2188](https://github.com/lean-cn-law/lean-cn-law/discussions/2188) 的四种判断模式单列。

## 复现

在仓库根目录用 Python 3.11+ 和 Lean 4.36.0 运行 `python -B docs/research/interpretation-impact/replay.py v8`。物业费提价运行 `python -B docs/research/interpretation-impact/replay.py v9`。两者使用临时目录，省略版本仍默认 v8。历史版本可换成表内版本号（兼容版为 v5-main）。[清单](versions.json) 按版本记录原包摘要、共享源文件、原始 SHA-256、末尾换行字节数、CRLF 标志及上游 Git blob。脚本还原原文件并校验，随后运行对应验证脚本。各子目录按内容去重，请通过入口复现。旧版说明中的直接执行命令适用于还原后的目录。

v9 基线为 `9b29779c`，清单中的归档摘要标识修订包。公开复核表补充了计数分解和复现说明，验证日志去掉了本机传输路径。文件摘要对应公开版本，Lean 与 Python 源文件按原包还原。v8 的模型取自上述主线提交。历史版本需先具备对应 Git 对象，浅克隆或未获取相关 PR 时可能缺失。可显式追加 --fetch-missing 通过已配置的 GitHub CLI 从原仓库按对象号读取并校验缺失文件。见各版 sources.json、v7 的固定提交及 upstream.json。未纳入仓库生产模块、注册表或现行规则。验证日志仅说明对应快照的本地结果。

部分历史脚本依靠 Python 断言逐行核对结果和检查公理白名单。请通过 `replay.py` 运行。入口在还原快照前拒绝开启优化的解释器。用 `PYTHONOPTIMIZE=1 python3 -B docs/research/interpretation-impact/replay.py v9` 可检查这一点，预期退出码非零，提示 `Replay requires assertions`，不得输出 `PASS`。

### 怎样复算表中的分项

下列分项按两张复核表的固定输入网格计算。回放日志打印汇总值，分项可按以下步骤从同一组输入推得。

**受遗赠（v8）**　按[分界与地位判断](v8/README.md)区分确定相反和转为待核。接受时，知悉日 17 至 76 共 60 天，乘两种查询日、两种意愿，得到 240 行确定相反。无声明时仅第 120 日查询有 16 天严格超过分界，乘两种意愿得 32 行。两项合计 272 行。恰在分界时，接受和放弃各 4 行，无声明 2 行，共 10 行转为待核。程序变化合计 282 行。

**物业费（v9）**　按 [Checks.lean](v9/Checks.lean) 的顺序，先在 81 组归并提价证据中应用 [Fee.region](v9/Fee.lean)。违规分类有 1 组是→否、7 组是→未定、1 组未定→否。每组再乘 81 组救济证据和 4 种金额输入。

| 判断 | 是→否 | 是→未定 | 未定→否 | 变化合计 |
|---|---:|---:|---:|---:|
| 违规分类 | 324 | 2,268 | 324 | 2,916 |
| 未缴抗辩 | 36 | 252 | 252 | 540 |
| 已缴返还 | 36 | 252 | 252 | 540 |

对抗辩或返还，两项附加条件共有 9 种组合。两项均为是时保留分类变化。合取为未定的 3 种组合会把是→否变成未定→否，保留未定→否，消解是→未定。合取为否时全部消解。因此三个方向的组数分别为 1、7、1 + 3 × 2，再乘另一项请求的 9 种组合和 4 种金额输入。只有第一列属于确定相反。

金额消失还要求原先支持返还且输入正额。固定 1 分或 100 分时，各有 (1 + 7) × 9 = 72 行，其中 9 行返还转为否，63 行转为未定。两个正额合计 144 行。无确定金额不能解释为返还零分。

## 本次范围与后续接口

本次交付 v1–v9 的研究快照和复现入口。v8 与 v9 各提供一张可人工核对的复核表。v7 仅在固定的历史提交上试验传递接口。正式节点登记、跨提交自动报告和主库集成留待后续验证。

- [x] 固定物业费提价事实，对照 strict 和 existingTerm。未缴请求比较抗辩，已缴请求比较返还及分值，分别保留不变输出。用未缴不返还定理检验复用。
- [ ] 与 maix00 核对 #2242 节点适用域、确定性和传递接口，分开域外、域内待核、确定相反。验证同一父判断如何传递或消解差异。
- [ ] 选取适合主库的最小证明集，补适用的映射和审计。研究快照不直接注册。由未参与撰写者审查。

## English summary

Run `replay.py` with Python assertions enabled. The launcher rejects optimized mode because archived checks rely on assertions. Of the 144 changes in quantified refunds, 18 correspond to a denial of support and 126 to an unresolved result. An unavailable amount does not mean zero.

The experiment compares two non-current readings of the legacy acceptance model. Of 924 inputs, 522 change an intermediate state. In 240 cases the procedural outcome stays unchanged. Of the 282 changed outcomes, 272 reverse a definite answer and 10 become unresolved. The proofs characterize the change domain, transfer an existing result to an equivalent implementation and demonstrate information loss. Counts come from executable checks. The archived experiments are isolated from the production library. Version 9 checks a rate increase against two remedies and a quantified refund across 26,244 reduced inputs. Integration with the declaration interface remains follow-up work.

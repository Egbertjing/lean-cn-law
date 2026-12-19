# 固定观察下界与真实候选回放

本地研究包。使用 Lean 4.36.0 和 Python 3，在本目录运行 python verify.py。脚本校验 sources.json 所列文件，使用空的临时输出目录重编，最后逐项核对 Audit.lean 的公理报告。validation.txt 为本轮记录。无需切换仓库分支。

- Fixed.lean 的 combined 证明 n 个候选中存在 k+1 项严格包含链时，预先固定的二值观察至少需要 max(⌈log₂ n⌉, k) 项。chain_upper 在只区分该链时取到 k。综合下界未声称处处可达。
- Replay.lean 使用 Shinyeiceblue 在 #2534 的回测及其 #2560、#2576、#2578 的候选。每组 checked 验证全部事实的适用域和候选输出。minimum 与 pairs 给出计划指定见证内的逐对 DisagreeOn 和任意固定二值测试的数量下界。依次为精神卫生 3 选 2 测、科普 3 选 2 测、枪支管理 5 选 3 测、成员大会 6 选 3 测。共 31 对、45 个答案。枪支示例按私有定义复写，精神卫生示例按原定理中的内联事实构造。未把未定当作否。候选仍未获法律复核。
- Days.lean 调用 LegacyAcceptance.proceduralStep。固定反事实 draftNotice，死亡日 0，知悉日 0 至 76，声明日 76 或无声明，查询日 77 至 140，两种参与意愿，截止时刻未知，无顺延。观察返回完整 PartyStep。same_classes 和 classes62 证明全日期与稀疏日期均按 n−15（自然数截断）产生 62 类。full_min、selected31 和 sparse_min 证明最少 31 项及指定构造、稀疏时最少 41 项。稀疏集含 140 及 77 至 136 间所有非 3 倍数日。
- Runs.lean 的 arbitrary_dates 和 Days.segment_minimum 按实际可同时覆盖的相邻分界连接成段，每段贡献 ⌈段长/2⌉。含第 77 天时可连接分界 17 和 18。一般式证明最优值存在，使用 Classical.choice。未实现最优测试导出器。
- sources.json 记录仓库原始文件的提交和哈希。个人信息事件和 RulePair 取 a960b286，其余共享依赖取 5057e07c，四个参与回放的模块取各自 PR 指定提交。仅验证这一组合及新增研究定理，未运行上游全仓 CI。未改动上游文件或候选。法律解释的效力、最优见证的唯一性、自适应提问和故障容忍均不属于这些结论。

回测出处 https://github.com/lean-cn-law/lean-cn-law/discussions/2534#discussioncomment-20479719
仓库来源 https://github.com/lean-cn-law/lean-cn-law

## 第二轮补充

同一目录下运行 python -B verify.py。先进行原文件哈希校验、空目录构建和全部显式定理的公理审计，再执行 Recount.lean 和 crosscheck.py。两种实现必须逐项相等。后一组为可执行统计，与内核定理分开报告。

### 内核定理

- §1.2 和 §4。Observation.compare 给出存在有限最优方案时的成本单调性。decoder_iff 在给定一个默认输出时证明函数可恢复判据。另有旧域缺失及精化改变补证的反例。
- §3.5。IncidentChecks.reduction 把原模型及指定变体的任意事实和应对方案归入四种模式。criterion、indispensable、sorted_triple 证明充分当且仅当三处分界各有见证，第一分界见证不可替代，三项按分界排序后恰好每类一项。matrix 将回放接入第五张掩码矩阵。
- §3.6。Masks.iff_disjoint 证明确定相反与补全集不交等价。每行保留原码和逐个翻转一个被遮位所得的码，各行这些码不相交。因此 n 行 m 列至少保留 n(m+1)−2^m 格。五张固定矩阵分别构造出 5、5、12、16、8 格的充分掩码，全部取到这个下界。该简单界针对这五例足够，未重证一般最优编码定理。
- §5.1–5.4。Fields.reconstruction 和 exactA/B/C 对所有字段掩码给出充要条件。独立阈值、声明、参与意愿等都保持既定粒度。Fields.boundaries 直接核验原模型的例子。Rank.old_rank 和 classes、five_onto 给出五类且恰好五类。
- §5.5。Intervals.exact_min 对任意 m≥2 证明允许全否时固定连续区间查询恰需 ⌈m/2⌉。区间使用半开表示，首尾也计一次分界。Rank.thresholds 和 three_bits 证明五类各需 4／3／3 问。
- §5.7。Rank.formula 刻画任意非空合法查询日集合的分界。rank 从 0 起每遇活跃分界加 1，classes、mono、onto 联合证明恰有 rank Q 76 + 1 类。failure 证明新增 121 后第 61、62 天不再同类。

### 两套实现交叉核对的统计

1. 第一行依次为事实数、应对数、变体改变的格数、四模式均通过数、三种分界的方案数、忽略排列的最优集合数。
2. 第二至四行按 A/B/C 给出案例总数、排除、补证、追加、参加。Python 还遍历每域 32 种字段掩码，核对充分集合数量与唯一最小方案。
3. 后四行按 {120,140}、{120,121,140}、120–140、77–140 给出输入数、日期类别数、沿用旧五类时涉及歧义的输入数、可区分无序日期对数。歧义数包含每个有多种输出的组内全部输入，不是误判数。

个人信息模型来源 https://github.com/lean-cn-law/lean-cn-law/discussions/2188

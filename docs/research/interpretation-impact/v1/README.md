# 固定观察下界与真实候选回放

本地研究包。使用 Lean 4.36.0 和 Python 3，在本目录运行 python verify.py。脚本校验 sources.json 所列文件，使用空的临时输出目录重编，最后逐项核对 Audit.lean 的公理报告。validation.txt 为本轮记录。无需切换仓库分支。

- Fixed.lean 的 combined 证明 n 个候选中存在 k+1 项严格包含链时，预先固定的二值观察至少需要 max(⌈log₂ n⌉, k) 项。chain_upper 在只区分该链时取到 k。综合下界未声称处处可达。
- Replay.lean 使用 Shinyeiceblue 在 #2534 的回测及其 #2560、#2576、#2578 的候选。每组 checked 验证全部事实的适用域和候选输出。minimum 与 pairs 给出计划指定见证内的逐对 DisagreeOn 和任意固定二值测试的数量下界。依次为精神卫生 3 选 2 测、科普 3 选 2 测、枪支管理 5 选 3 测、成员大会 6 选 3 测。共 31 对、45 个答案。枪支示例按私有定义复写，精神卫生示例按原定理中的内联事实构造。未把未定当作否。候选仍未获法律复核。
- Days.lean 调用 LegacyAcceptance.proceduralStep。固定反事实 draftNotice，死亡日 0，知悉日 0 至 76，声明日 76 或无声明，查询日 77 至 140，两种参与意愿，截止时刻未知，无顺延。观察返回完整 PartyStep。same_classes 和 classes62 证明全日期与稀疏日期均按 n−15（自然数截断）产生 62 类。full_min、selected31 和 sparse_min 证明最少 31 项及指定构造、稀疏时最少 41 项。稀疏集含 140 及 77 至 136 间所有非 3 倍数日。
- Runs.lean 的 arbitrary_dates 和 Days.segment_minimum 按实际可同时覆盖的相邻分界连接成段，每段贡献 ⌈段长/2⌉。含第 77 天时可连接分界 17 和 18。一般式证明最优值存在，使用 Classical.choice。未实现最优测试导出器。
- sources.json 记录仓库原始文件的提交和哈希。共享依赖取 5057e07c，四个参与回放的模块取各自 PR 指定提交。仅验证这一组合及新增研究定理，未运行上游全仓 CI。未改动上游文件或候选。法律解释的效力、最优见证的唯一性、自适应提问和故障容忍均不属于这些结论。

回测出处 https://github.com/lean-cn-law/lean-cn-law/discussions/2534#discussioncomment-20479719
仓库来源 https://github.com/lean-cn-law/lean-cn-law

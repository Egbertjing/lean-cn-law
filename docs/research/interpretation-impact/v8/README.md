# 法律解释变更复核表 · 受遗赠双读法

研究包 v8，2026-12-17。使用 Lean 4.36.0、Python 3.10+，在解压目录运行 `python -B verify.py`。脚本校验 upstream.json 所列 Git blob，从空输出目录重编，核对六个研究模块全部 76 条显式定理的公理依赖，再逐输入复算。Review.lean 新增 24 条定理。validation.txt 为实测记录。v1–v7 另存。主线独立版不导入 #2242 的草稿接口，v7 的对接实验保留在原包。

## 1　范围与来源

固定 [主线 49c63b7b 的 LegacyAcceptance.lean](https://github.com/lean-cn-law/lean-cn-law/blob/49c63b7be475ff5be7671ecc8f94fe1f174d1c11/CnLaw/Semantics/CivilCommercial/Succession/LegacyAcceptance.lean)。沿用原模块所列民法典第201、203、1121、1124、1133条及继承编解释（一）第44条之模型背景。以下身份按模块 Reading 和 lateNoticeStatus 记录。本次未独立核查法律文本或确认适用效力。

- A 为 caseDeath，死亡日起算。模型注明原个案及时获知，将其外推至迟知情形为 unverified。
- B 为 draftNotice，知悉死亡日起算。模型注明源于征求意见稿，标为 counterfactual。两者均不进入现行规则集，见原模块 late_notice_comparisons_outside_current。A′ 只改 A 的计算实现，没有新增法律解释。
- 模型假设生前已知受遗赠，死亡日为 0，知悉死亡日 n 从 0 至 76，查询日 q 为 120 或 140。声明为第 76 日接受、放弃或无声明，意愿取两值。无顺延，截止时刻证据未知。排除争议声明、日期缺失和事后声明等输入。日数均为本实验相对坐标。
- A、B、A′ 的实验适用域均为上述 C，交集为 C，两个方向增减均为空。此处主动固定同一实验域，没有主张两种法源的真实适用域相同。domains、common 证明域与非空见证。inDomain 外层 none 表示域外，some none 表示域内待核。

## 2–5　唯一竞争对及上层判断

唯一竞争对 A/B 已比较。统一使用 states → judge，固定证据、意愿、日历、版本和查询日，只改 Reading。links 对齐原 proceduralStep；B 复用 Fields.reconstruction。期限状态为查询日窗口和可选声明日窗口，无声明时第二项不适用。以下判断由同一完整 PartyStep 投影，彼此有关联，不代表多个独立法条。

| 比较对象 | 判断和前提 | 旧值与新值 | 结论与 Lean 证据 | 复用范围 |
|---|---|---|---|---|
| A → B | 声明期限，n=75，q=140，接受，不愿主动参加 | 逾期 → 期限内 | local_diff，沿用 march_declaration 的程序见证 | 该案不等价 |
| A → B | 完整 PartyStep，同一事实 | 排除 → 追加为共同原告 | local_diff、Impact.delta | 接受 n<16、放弃 n≠16、无声明 n<q−60 时保持 |
| A → B | 当次是否指令追加为共同原告，joinNow 为 Bool | 旧值假，恰在非放弃、n 大于分界且不愿主动参加时变真 | join_iff、waiver_join_preserved | 全部放弃输入均保持，待核时也未发出追加指令 |
| A → B | 当次是否要求补证，pending 为 Bool | 旧值假，恰在 n 等于分界时变真 | pending_iff、pending_preserved | 全部非边界输入保持 |
| A → B | 本模型是否给出保留当事人地位的确定结果，retained 为 Option Bool | 排除为否，参加或追加为是，待核为未定 | strong_diff、concrete_opposite、partition、disjoint | 非放弃且 n 大于分界时确定相反，边界上须另列未定 |
| A → A′ | 完整程序结果 | 全 C 一致 | equiv | 原排除结论迁移见 migrated 与 migrated_all |
| A → A′ | 当次追加指令 | 全 C 一致 | all_equiv 第 2 项 | 保持 |
| A → A′ | 补证要求 | 全 C 一致 | all_equiv 第 3 项 | 保持 |
| A → A′ | 保留地位的三态判断 | 全 C 一致 | all_equiv 第 4 项 | 保持 |

分界对接受和放弃均为 16，对无声明为 q−60。Impact.absorbed 证明状态改变而程序结果保持恰在放弃且 n>16。Impact.transfer_iff、reuse_C 对前提固定、只依赖事实与输出的旧性质将复验限制到输出变化域。waiver_transfer 示范放弃时既无参加也无追加指令；不能从待核推出实体否定。

## 6　等价替换与旧证明

A′ 用 clock 直接将日期与 60 比较，无需调用 anchor 或日历。clock_exact 只针对死亡日 0、无顺延且时刻证据未知，state_equiv 核对中间量，domains 和 all_equiv 核对域和全部指定输出。migrated 使用仓库原定理 march_declaration 的旧结论及 equiv，迁移到 A′；migrated_all 对全域使用 Impact.old_ex。未声称任意旧证明源码自动兼容。

## 7　信息损失

固定 B、q=140、接受且不愿主动参加。n=10 与 75 的查询期限 Q、声明类型、先后顺序 O、意愿完全相同，遗漏的声明期限状态 S 分别为逾期和期限内。前者排除，后者追加。loss_pair、loss 和 loss_C 实际调用 Observation.noDecoder，证明只读这四项的函数不能在这个切片乃至全 C 恢复追加指令。没有否定加入 S 的恢复方案。

## 8　明示否定与未定

n=16，q=140，放弃且不愿主动参加，A 排除，B 待核。negative_unknown 证明 some false 与 none 都不能通过“是否肯定”测试，但完整状态不同，且不构成双方确定相反。n=77 是域外对照。明确区分当前程序指令与未决实体状态。

## 复算

| 声明 | 输入 | 期限变化 | 程序变化 | 差异消解 | 确定相反 | 否转未定 |
|---|---:|---:|---:|---:|---:|---:|
| 接受 |308|244|244|0|240|4|
| 放弃 |308|244|4|240|0|4|
| 无声明 |308|34|34|0|32|2|
| 合计 |924|522|282|240|272|10|

Checks.lean 逐行输出原模型、组合函数、A′ 与各投影。Python 按截止日规则另算，924 行均相符。程序结果不变 642 行。数量来自执行复算，条件由 Lean 证明。此为同一侧对话的本地验证，不替代独立审查、全仓 CI、法学复核、双语映射及 PR 集成。
